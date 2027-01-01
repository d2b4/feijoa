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
   - **Evaluation with the kernel's evaluator (`Feijoa/Extract/Reduce/`, [ADR-30](../decisions/adr-30-one-evaluator.md)):** `extWhnfTm` and `extWhnfTy` call the kernel's `headTm` and `headTy` with an empty list of faces and with `def`s unfolded. They let an `unglue` compute on a `glueTm` when the annotations agree after evaluation ([how](kernel.md#when-unglue-computes-on-glue)), and so the extractor computes what the kernel computes. `extNormTy` decodes `El`/static `Glue` heads inside expected types, declaration types, eliminator motives, lambda domains, and `com` type lines; `extWhnfTm` symbolically evaluates the heads of `.app`, `.fst`/`.snd` (directly projecting equivalence pairs without lowering contractibility proofs!), `.papp`, and `.unglue`.
   - **Complete cofibration satisfaction & refutation (`extCofSatBool`, `extCofEval0`, `isRefutable0`):** `extCofSatBool DSub.id` decides empty-context entailment `[] ⊢ φ` in linear `O(|φ|)` time at arbitrary dimension `d` (`extCofSatBool_id_iff`, `extCofEval0_iff`), and `isRefutable0 φ := entailsDec 0 [φ] .cbot` decides 0-dimensional refutation `[φ] ⊢ ⊥` via the shared `Rules`-layer decider `Feijoa.Rules.CofDec` (`isRefutable0_iff`), constructively refuting universal boundary cofibrations (including conjunctions and nested quantifiers) emitted inside [Angiuli et al.](../bibliography.md#angiuli-et-al-2021) §2.11 `comGlueReduct` while reducing in Lean's kernel by `rfl`.
   - **Static cubical & `Glue`/`ua` residualization:** Reduces `papp (plam body) r`, `split` under statically true faces (`extCofEval0`), `glueTm`/`unglue` face & β-rules, `com`/`fhcom` endpoint-reflexivity (`r = r'`) and true tube faces (`extCofEval0 φ`), **refutable-tube `com`/`fhcom` restricted strictly to `A'.isF2Skeleton = true`** (`com_refutable_extRelSh` indexed by `EShape`, so `El (ua e @ i)` is NEVER erroneously erased!), and symbolic `com` on `.glue` (`comGlueReduct`), `.pi` (`comPiReduct`), `.sigma` (`comSigmaReduct`), and `.u l` (`comUReduct`).
   - **ANF `letIn` sharing & opt-in `--lift-bool`:** Computational `.app (.lam A body) u` redexes lower to `IRExpr.letIn irU eB` (preventing exponential subterm duplication in `natAddViaParity`, while falling back to static β-reduction on `.cannotInfer` or `.liveCubicalOp`, [which copies the argument](#arguments-computed-once-593). Terms that failed [are remembered](#deeply-nested-programs-617-632-661)). When `--lift-bool` (`liftBool = true`) is passed, refutable-tube `com` over `.el (.papp (.boolRec C scr p1 p2) (.var 0))` with dimension-independent `scr` (`tryUnshiftTm0`) and non-dependent motive `C` (`tryUnshiftTyVar0`) hoists `scr0` into `IRExpr.ite` and lowers both branches independently, backed by `liftBool_com_branch_hasType` and `extractToIRWith_sound_erased` / `extractWith_sound` strictly within `[propext, Quot.sound]`.
   - Unfolds transparent `def` declarations (rejecting reachable `axiom` with `DEPENDS_ON_AXIOM` and reachable `opaque` with `DEPENDS_ON_OPAQUE`—while ignoring `axiom`/`opaque` occurrences inside erased `PathP` proofs or `com` type lines!).
   - Lowers `boolRec`, `natRec`, `sumRec`, `lam`/`app`, and `pair`/`fst`/`snd` into intrinsically typed `CoreIR`.
3. Any remaining unreduced cubical operation (`papp` on a variable, `abort`, stuck `split`/`com`/`fhcom`/`glueTm`/`unglue`, runtime `dynUA` in strict mode, or unbounded `dynNatUA` in both strict and `--lift-bool` modes) returns `.error (.liveCubicalOp chain)` (`LIVE_CUBICAL_OP`).
4. **Hardened CLI export contract (`Feijoa/Audit.lean`):** `Feijoa.CLI.extractSurfaceFromFiles` rejects non-empty `entryDecl.assumptions` by default (`ENTRY_HAS_ASSUMPTIONS`, opt-in `--allow-erased-assumptions`), accept `--lift-bool`, derive `hasErasedInputPreconds` from the exact `extNormTy`-decoded `ExtractedProg.shape` (`EShape.hasErasedInput`, proved meaningful by `extractToIRWith_noPreconds_sound`), emit entry name / assumption list / erased-input-precondition metadata in generated headers (`emitLeanModuleWith`) and `--json`, and prove `extractSurfaceFromFiles_sound` universally over `liftBool` (see `Feijoa/Audit.lean` for live clauses).

**Worked examples (verified end-to-end in `F2`–`F3`):**
- **`F2` (`examples/NatPaths.fj`):** `certAddComm` constructs `(add m n, refl (add m n))` and transports it via **dependent `coe`** along the cubical proof `add_comm m n` to return `Sigma (s : Nat) * PathP (_. Nat) (add n m) s`. Stage 1 erases both `coe` and `PathP` (with zero erased input preconditions), yielding a zero-overhead `Nat → Nat → Nat` executable running `[500000, 1] -> 500001`.
- **`F3` (`examples/Univalence.fj`):** Both forward `negByUA : Bool → Bool` (`coe 0 1` along `ua negEquiv`) and reverse `negByUARev : Bool → Bool` (`coe 1 0`, exercising `comGlueReduct` contraction/fiber projection) check with empty assumptions `[]`, residualize in strict mode (`liftBool = false`) straight down to Boolean negation (`1.80 ns/call` vs. `1.78 ns/call` for direct `notBool`, **`1.01×`**), verify `--verify` (`rfl`), and flip both Boolean bits in standalone zero-import native binaries. `dynUA` fails with `LIVE_CUBICAL_OP` in strict mode and hoists cleanly under `--lift-bool` (`[true, true] -> true`, `[false, true] -> false`, etc.); `dynNatUA` fails with `LIVE_CUBICAL_OP` in both modes.
- **`F3` (`examples/BinNat.fj`):** `natAddViaParity : Nat → Nat → Nat` transports `parityAdd : ParityNat → ParityNat → ParityNat` across `ua parityEquiv : PathP (_. U 0) ParityNat Nat` (built from full half-adjoint equivalence `haEquiv`, `secParity`, `retParity`, `cohParity`). Stage 1 completely eliminates all `Glue`/`com`/equivalence proofs, leaving `fromParity (parityAdd (toParity m) (toParity n))` running `[500000, 1] -> 500001` in `4.82 ms` standalone native C!
- **`F4`–`F5c` verified (`examples/List.fj`, `examples/Circle.fj`, `examples/surface/{Suspension,Truncation,UniversePoly,Identity}.fj`):** `List A` lowers to `DataTy.list`, `IRTy.list`, `CoreIR.{nil,cons,listFold}` (backed by tail-recursive `listFoldHost`), and verified JSON array `[...]` codecs for unbounded list extraction (`certAppend`, `reverseNat`, `mapSucc` on 20,000-element JSON lists with O(1) stack, `flattenNat`); `S¹`, `Trunc A` (incl. `coeTrunc`), and Swan's `Id A a₀ a₁` (erased in `eraseCoreShape` alongside `PathP`, with static `idRec`/`coeId` reduction) stay inside static cubical residualization so all `Circle.wind*`, `Surface.LoopSpace.windDecode*`, `Surface.Suspension.certSuspEmptyBit`, Singleton-extracted `Surface.Truncation.certTrunc{Bit,Two}`, and Swan-`Id` `Surface.Identity.certIdAdd` & `Surface.Identity.certIdNotByUA` (lowering `transportId` through `J` on `uaId notEquivPoly`!) pass `--verify` (`rfl`) and run natively (while live `Circle.winding`, `windRoundTrip`, `openSuspBit`, `openTruncBit`, and `openIdUse` are rejected with `LIVE_CUBICAL_OP`). In `F5b`, exported entries must be monomorphic (`levelParams = 0`; polymorphic entries like `Surface.UniversePoly.liftOut` are rejected with `NON_DATA_EXPORT_TYPE`), while calls to universe- and type-polymorphic helpers instantiate to ground levels and monomorphize cleanly via `Residualize/`'s `.app` whnf fallback (`Surface.UniversePoly.certPolyUA` through polymorphic `ua.{0}` and `Surface.UniversePoly.certPolyLiftNat` through polymorphic `Lift.{0, 1}` pass `--verify` `rfl` and run natively).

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
         | natFoldStop z s n                      (* a fold that stops where s does not need the rest, via optDemand *)
         | natCase z s n                          (* M9.3 verified O(1) non-recursive Nat.casesOn via optCase *)
         | pair a b | fst p | snd p | inl a | inr b
         | sumCase u v s
         | lam body | app f u                     (* internal higher-order; first-order DataTy at export boundary *)
         | letIn e1 e2                            (* F3 ANF sharing — verified *)
         | nil | cons h t | listFold z c l        (* F4 tail-recursive listFoldHost *)
         | listFoldFun z c l                      (* a fold to functions, run from the front, via optDemand *)
         | listFoldStop z c l                     (* a fold that stops where c does not need the rest, via optDemand *)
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
| `a * ih` or `ih * a`, for such an `a` (#586) | `natOp pow`, then `natOp mul` unless the starting value is the literal 1 |
| `fun y q u => match u with \| zero => ih y (succ q) y \| succ u' => ih y q u'`, the step of `nat_div_mod` (#586) | One `natOp div`, one `natOp mod`, and sums and differences around them |
| `fun b => match b with \| zero => u \| succ b' => ih b'`, where `u` does not use `ih` | Two `natOp sub`, which say how far apart the numbers are, and one case split |
| the same with `succ (ih b')`, as in `nat_min` | The same with one `natOp add` in each branch, for the steps that were counted |
| any other `fun a => ...` | `natFoldFun`, which starts at `n` and makes the recursive call only where the step makes it |

Two small rewrites let these shapes appear: applying a function that only does one operation becomes the operation, and a case split that puts a `Sum Unit Unit` together again is dropped, since that is what erasing the proofs of a decision leaves in `nat_dec_paths`. `IRExpr.eval_optNat` (`[propext, Quot.sound]`) proves that the pass keeps the value of every expression, so the extraction theorems keep their statements. The emitted program calls `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div` and `Nat.mod`, whose compiled form was already trusted with the Lean compiler. The reading and printing of numbers also calls `Nat.pow`, with exponents up to 16. A power is computed by squaring (`natPowHost` in `Runtime.lean`, with `natPowHost_eq`). The compiled `Nat.pow` stops the program when the exponent is 2³² or more, where the fold could still return: `0 * 2 ^ n` is `0`. For the same reason a power times a number that is `0` is not computed (`IRExpr.powMul`), and neither is a factor or a base that takes work when `n` is `0` (`IRExpr.repeated`).

The step of `nat_div_mod` is that of Rocq's [`divmod`](../bibliography.md#rocq-division-of-naturals). It counts `u` down from `y`, and each time `u` runs out it adds one to the quotient `q`. After `n` steps the quotient is `q + (n + y - u) / (y + 1)`. Remainder, divisibility, greatest common divisor and least common multiple in `lib/` all run it, and Euclid's algorithm then takes a number of steps that depends on the number of digits.

**What it does not do.**

- `natFoldFun` takes one step at a time. A division written in another way than the library's, such as by repeated subtraction, takes one step for each unit of the quotient or more. A step that does work after the call still needs stack in proportion to the smaller number. Under `extract --run` that is more stack than before the pass: a minimum that adds two at each step ran on 3,000,000 twice and now overflows the stack, though it still runs on 2,000,000 twice ([log](../research-log/2026-12-29-folds-over-nat.md)). The compiled program needs less memory than before.
- A step that is not written as a `fun` keeps its fold. It may compute something once and use it in every call, and running it from the top could compute it once for each call.
- A power needs memory for all its digits. A program that uses only a part of them, such as the last three, still computes all.
- Folds over lists have no closed forms. They stop early and start at the front, as [described below](#folds-that-stop-early-592-599).
- A recursion whose result has only a few values, such as the parity of a number computed by `negb`, takes one step for each unit: 0.3 s for 10⁸. No function of `lib/` that extracts is of this kind.
- The kernel does not use this. Its [literal evaluator](numerals.md#62-the-literal-evaluator) recognizes fewer shapes: it has closed forms for the library's addition, multiplication, power, subtraction and division, and none for comparison or for a step with its arguments in the other order.

**What others do.** Every system we looked at represents numbers in binary and replaces the arithmetic functions:

- Rocq leaves it to the user. The library file [`ExtrOcamlNatInt`](../bibliography.md#rocq-extraction-of-nat) maps `nat` to OCaml's `int` with "efficient (but uncertified)" replacements for named functions, and warns that the mapping alone "does not change the complexity of functions".
- [Lean](../bibliography.md#lean-4-natural-numbers) and [Agda](../bibliography.md#agda-built-in-naturals) replace named functions, in Agda those that the user binds with a pragma. Agda first checks that the definition satisfies the equations of the operation, which is close to recognizing its shape. It has such a check for exactly this division (`NATDIVSUCAUX` and `NATMODSUCAUX`), and computes it with the same formula. Agda's binding of the function by name is what we do without.
- [Idris 2](../bibliography.md#idris-2-naturals) replaces its own `plus`, `mult`, `minus`, `equalNat` and `compareNat` by name, and recognizes conversions between `Nat` and `Integer` by the shape of their definition.
- For exact real numbers, [Krebbers and Spitters](../bibliography.md#krebbers-and-spitters-2013) made the operations 100 times faster with rationals over fast integers, which they write as a separate implementation behind an interface.

**Alternatives.**

- *Bind library names to operations,* as those systems do. It is simpler, and a library's `add` would be fast however it is written. But the extractor would depend on names in `lib/`, and each binding would need a proof about that definition. `optNat` recognizes the shape, as the kernel's literal evaluator does, and one proof covers every definition. The cost is that a definition of another shape stays slow without a warning.
- *Write the integers of `lib/` in binary.* That would help the kernel too. It changes statements ported from Quince, and unary programs in other libraries would keep the problem.
- *Only run folds to functions from the top.* That bounds the memory, but the fourth decimal of √2 would take 14 s and each further one 100 times longer.
- *Document the limit.* The sponsor asked on 2026-12-29 for the cause to be fixed, and on 2026-12-30 for such defects to be investigated without asking.

**What would change this:** a program people want whose recursion has none of these shapes. A binding from names to operations could then be added beside the pass. Measurements: [the first shapes](../research-log/2026-12-29-folds-over-nat.md), [division and powers](../research-log/2026-12-30-division-powers-long-numbers.md).

#### Folds that stop early (#592, #599)

**The problem.** `listFold` starts at the end of the list and computes every recursive result before the step that may use it. That has two costs:

- **Work that nobody needs.** An insertion into a sorted list visits all of it, even when the item belongs at the front. It is much worse when the recursive result is itself a call of an outer recursion. In the usual merge, the inner recursion on the second list has a branch that calls the merge of the rest of the first list. All of those merges ran, one for each suffix of the second list, so the time was exponential: two lists of ten took 3.6 million steps (#599).
- **Work repeated at each call.** When the result of the fold is a function, each call of it went through the whole list, so a merge with the inner recursion delayed was quadratic (#592). Folds over `Nat` had the same problem (#568).

**What the extractor does.** The last pass, `IRExpr.optDemand`, computes a value only where it is used. It works from the inside out, on `let`s and on two kinds of fold:

- A `let` moves into the branches that use its value, if another branch does without it. The argument of a function that is written out counts as a `let`. So `orb a b` computes `b` only when `a` is false, and a merge stops early too if it picks its result through a helper function or names the recursive result before it compares. The value moves as it is when one place uses it or when it is small. When several places use a large one, the `let` binds a function that computes it, and each of them calls it, so the program does not grow. A value never moves into a `fun` or into the step of a fold, which may run many times.
- A fold over a list to functions, whose step is a `lam`, becomes `listFoldFun` ([`optNat`](#folds-over-nat-568) already did the same for `Nat`). It starts at the front and makes the recursive call where the step makes it, as `natFoldFun` does.
- For any other fold, over a list or a number, `IRExpr.early` splits the step at its case distinctions, conditionals and `let`s. A branch that does not use the recursive result gives its value and ends the fold. One whose result is the recursive one, as when a search goes on, says only that. Any other becomes a function from the recursive result (`FoldStep` in `Runtime.lean`). If there is a branch of the first kind, the fold becomes `natFoldStop` or `listFoldStop`. This goes down from the front, keeps the functions in a list, stops at the first step that has its value, and then applies the functions to it, the last one first.

A fold where only the last step has no recursive result (`match t with | nil => ... | cons ...` on the rest of the list) keeps its loop, since stopping there saves nothing. So does a step that needs the recursive result to choose its branch.

**Costs.** Neither `natFoldStop` nor `listFoldStop` uses more stack than the loop, because the functions wait in a list. A search keeps no function, so it needs no memory for its steps. Over numbers the list also has a limit. When a million functions wait, `natFoldStop` goes on without keeping them. It then goes up again from where it stopped and computes each of these steps a second time. A fold over a list holds one function for each item that it passes, which is less than the loop holds for it.

| 300 million steps down to 0 | Loop | Keeping every function | Now |
| --- | --- | --- | --- |
| a search | 1.1 s, 9 MB | 4.2 s, 7.1 GB | 0.2 s, 9 MB |
| counting the steps | 1.7 s, 9 MB | not run (712 MB for 30 million) | 0.9 s, 32 MB |

**What is proved.** `natFoldStopHost_eq`, `listFoldStopHost_eq` and `listFoldFunHost_eq` say that the new runtime functions compute what `natFoldHost` and `listFoldHost` do, `IRExpr.eval_early` that the two forms of a step agree for every recursive result, `IRExpr.eval_sink` that a value may move, and `IRExpr.eval_optDemand` that the pass keeps the value of every expression (`[propext, Quot.sound]`). So the extraction theorems keep their statements.

**What others do.**

- [Lean](../bibliography.md#lean-4-structural-recursion) compiles a structural recursion from what the user wrote, with a direct recursive call at each place where there was one, and not from the recursor that its kernel checks. Rocq, Agda and Idris 2 also compile functions with recursive calls in them, so they never see this problem for a function that was written that way. Feijoa's core has only the recursor, and the extractor starts from core because the theorems are about core.
- [Berger, Lawrence, Nordvall Forsberg and Seisenberger](../bibliography.md#berger-lawrence-nordvall-forsberg-and-seisenberger-2015) met it in Minlog, whose programs also use recursion operators and are evaluated eagerly: its general recursion computes the recursive call "regardless of whether it is going to be used or not". They translate to Haskell, where laziness avoids it, and report large gains in some cases.
- GHC moves a `let` into the one branch that uses it, which [Peyton Jones, Partain and Santos](../bibliography.md#peyton-jones-partain-and-santos-1996) call floating inwards. As here, it never moves one into a function, because each call would compute the value again.

**Alternatives.**

- *Pass the recursive result as a delayed computation, as Haskell does.* A step that uses it twice would compute it twice, or the runtime would need a memory cell that CoreIR's evaluator does not have. The calls would also be nested on the stack.
- *Turn each such fold into a function of a dummy argument, which calls itself where a branch needs the result.* A trial that is not public did this for the same defect, and the part of the pass that moves `let`s comes from it. Its folds have no list of waiting functions but nest on the stack: compiled programs overflowed between 10 and 30 million steps, and `extract --run` between one and three million. On its test programs ours is as fast, takes half the memory where it counts down, and does not overflow.
- *Emit a recursive Lean function for each fold.* That is what a programmer would write. It needs stack in proportion to the length of the list wherever the call is not the last thing, and `IRExpr.eval` would no longer be the function that runs.
- *Ask authors to delay the recursion themselves.* They would have to know how the extractor runs a fold, and the usual merge would stay exponential without a warning.

**What it does not do.** A step that computes something large from the recursive result before it chooses a branch keeps its loop when two branches or more use that value. So does one where the branch that needs no recursive result is inside a pair.

**What would change this:** a step that is slow to compute and waits more than a million times, so that computing it twice shows, or a program that people want whose step has one of the shapes in the last paragraph.

#### Arguments computed once (#593)

**The problem.** The extractor turns `f u` into a `letIn` that computes `u` once, but only if it can lower the body of `f` without being told its type. A pair or an injection does not say which type it has. For these it substituted `u` into the body, so `u` was computed at each use. That hit every function that takes a type as an argument and returns a pair, such as `tick m := (succ (fst m), snd m)`. In a recursion the copies multiply: counting to `n` with `tick` made `2^n` calls. `fst` and `snd` of a call had the same fault in another place. The extractor evaluated the call to a pair and took one part, which put a copy of the argument at each use in that part.

**What the extractor does.**

- When it unfolds a constant applied to arguments, it knows the type from the declaration (`spineTy`), and lowers the unfolded function at that type (`withSpineTy`). It still substitutes if this fails, for example where the body uses a path between types.
- For `fst p` and `snd p`, where `p` evaluates to a pair, it unfolds `p` one step at a time (`callHead`) and looks at each argument that a program has to compute. If the part uses the argument more than once, or inside a function or the step of a recursion (`timesUsed`), it lowers the argument as a `let` around the part of the rest, and goes on from there. Any other argument is substituted. So are types and proofs, and what costs nothing to repeat: variables, literals, functions, and pairs and parts of these (`isCheap`). If it reaches the pair without a `let`, it takes the part of the pair. So `fst` of a function that returns two results does not compute the second.
- If the head of `p` is a recursion, it lowers `p` whole and takes the part of the result. It does this only if a program can hold a value of the type of `p` (`lowersAsPair`). A fraction of `Numbers.Rationals` can't be held, because the type of its proof depends on the denominator. Without the question, each level of a nested sum of rationals was lowered twice for each use, once in vain, and extracting a sum of nine took over two minutes. It takes 1.3 s with it. `tests/boundaries.sh` limits how the cost grows up to 33 terms.
- `IRExpr.optDemand` then takes the part in the branches that build the pair (`IRExpr.part1` and `part2`), and drops a `let` that only the other part used.

**What is proved.** The steps are judgmental equalities, so `lowerTmWith_sound` keeps its statement: `spineTy_sound` says that the type from the declaration is the type of the term, and `tmEq_withSpineTy` that the term with its type equals the one without. `callTy_sound` says the same for the type of a call, and `headStep_sound` that each step of the unfolding gives an equal term, so that `partOfCall_fst` and `partOfCall_snd` hold: what is lowered in place of a part of a call equals it. `IRExpr.eval_part1` and `eval_part2` say that the part keeps its value (`[propext, Quot.sound]`).

**The rule is that of an inliner,** which must not repeat work ([Peyton Jones and Marlow 1999](../bibliography.md#peyton-jones-and-marlow-1999)). `timesUsed` counts what that paper calls occurrences: once, once inside a function, or more often. The elaborator follows the same rule for [local `let`](elaborator.md#sharing-in-local-let).

**Alternatives.** *Lower the whole call for each part.* A first version did this. In a chain of functions that each use both parts of the one before, as `p2 n := (snd (p1 n), fst (p1 n))`, the text of the call doubles at each level: extracting 16 levels took over a second and each two more took four times as long, although the program is small in the end. *Share every argument that has to be computed.* A second version did this. It also lowered arguments that the part never uses, such as the numerator when it took the denominator of a sum of fractions. A sum of 16 fractions then took over two minutes to extract. *Guess the type of a pair from its parts.* A pair can have several types, because the type of the second part may mention the first, so the guess would not be the type that the proof is about. *Merge equal expressions afterwards.* Lean's compiler does this for native programs, which hid the fault there. `extract --run` has no such pass, and the text would still grow with each copy.

**What it does not do.** `fst` of a call whose head is a recursion computes the whole pair, also what only `snd` would need, because the step of the recursion may use both. A pair that is written as an argument is computed whole, as in any eager language, also when the function uses one part. An argument is still copied where the body cannot be lowered at its type, as with those fractions, and where its value decides a `match` on the way to the pair. And the uses are counted in the text of the part: if a call there ignores an argument, the count is too high, and the extractor may lower a value that it then drops.

#### Recursions over the numbers below `n` (#615)

A program over `Fin n` holds an element as [its number](#an-element-of-fin-n-is-a-number-adr-35). The number alone does not make it fast. The recursion for a sum passes `fun x => c (inl x)` to the next step, so after `k` steps an element goes through `k` functions. A sum of 10,000 terms took 0.22 s where a loop takes 0.004 s, and a search for a repeated value among 10,000 did not finish in 6 s. Two passes, in `CoreIR/Loops.lean` and `CoreIR/SimpFast.lean`, turn these recursions into loops:

- **Simplify** (`IRExpr.simp`). `inl x` is `x` now, so `fun x => c (inl x)` is `c`. The pass also puts a value in place of its variable where no work is repeated: a variable, a literal, a function that is used once, or an expression that is used once, at a place that is always computed. A pair does not go into a function or a loop, where it would be built again each time. The two arguments of a function go in together. One after the other, each left a variable behind, and a chain of 400 calls such as `add (nat_mod a 7) (...)` took 6 s to extract. It does not copy a function. A first version copied short ones, and made a chain of 18 functions, each calling the one before twice, into a program of 11 MB. The number after a variable is copied too, but not to a place where another `succ` stands already. Otherwise a chain of `let x2 := succ x1 in let x3 := succ x2 in ...` would grow to the square of its length. The pass drops a value that nothing uses, and a case split that puts its number or sum together again. To decide, it has to know how each variable is used. `IRExpr.simpU` counts the uses of all variables in one walk and hands them up, as GHC's [occurrence analysis](../bibliography.md#peyton-jones-and-marlow-1999) does, and `IRExpr.simpFast_eq` proves that it gives the program of `IRExpr.simp`, which looks at each `let` by itself. Extracting a chain of 800 `let`s took 93 s with `simp`, and takes 3 s.
- **Take out arguments that never change** (`IRExpr.foldPass`). When each step passes its own arguments on, the fold to functions becomes a function that runs a plain fold. This is the [static argument transformation](../terminology.md#static-argument-transformation). It is done only if every use of the recursive result is a call with exactly the step's arguments, outside any function or inner fold. The number of turns and the base case are computed once, before the new function, because a program may call it many times. And it is done only if the loop takes no more turns than the recursion did (`IRExpr.canLoop`). The recursion stops where a step does not need its result. A loop can stop only where the branch that decides this is the whole step ([folds that stop early](#folds-that-stop-early-592-599)). So a step such as `succ (match ... with | zero => 0 | succ _ => f k c end)` stays a fold to functions.
- **Start a fold where it first does something** (`IRExpr.foldFrom`). An equality test on `Fin n` goes down from `n`. As long as both numbers are smaller than the counter, a step only hands on the result of the next one. `IRExpr.waits` finds the number `m` from which on this is so, here the larger of the two, and the fold begins at `m` instead of `n`. The test is decided there at once.

The last two are one pass over the program, `IRExpr.optIndex`. `IRExpr.optAll` runs all passes in the order that the entry uses. It simplifies seven times, because one walk does only what it sees: the first puts a function where it is called, the next puts the arguments into it, and another removes what is left over. The loop pass runs twice, and arithmetic is recognized (`optNat`) in between, so that an outer recursion sees its inner one as a loop or as an operation on numbers. We found these numbers by trying programs. A program that needs more rounds keeps its meaning and is only slower. One more round of everything saved no step in 5,100 runs of [random programs](../../FeijoaTests/RandomPrograms.lean).

**What is proved.** `IRExpr.eval_simp`, `IRExpr.eval_optIndex` and `IRExpr.eval_optAll` in `CoreIR/LoopsSound.lean`: the passes keep the value of every expression. `IRExpr.simp_nodes_le` in `Feijoa/Cost/Loops.lean`: simplifying at most doubles a program. That holds for any number of rounds together, because `IRExpr.grown`, which counts the nodes and the copies of `succ` that can still come, never gets larger. `IRExpr.optIndex_nodes_le`: the loop pass adds at most 531 nodes for each recursion over a number, and with the copies of `succ` it at most doubles the rest. `Feijoa/Cost/LoopSteps.lean` bounds the steps of each walk that the passes make, such as a substitution or the search for the recursive calls: at most the size of the program times the work at one variable. `IRExpr.simpU_steps_le` and `IRExpr.optIndex_steps_le` bound all the walks of a pass together: for a program of size `n` they take on the order of `n⁴` steps at most, and the types that they compare add to that. These are limits for the worst case, and far above what programs take, because they let a value go in at every node and pass as many binders as the program has nodes. In the chain of `let`s above, the time grows with the square of the length.

**What is tested.** That a program never takes many more steps than before is not proved ([#764](https://github.com/d2b4/feijoa/issues/764)). Both conditions for a loop above are here because versions without them made programs slower without bound: one computed the number of turns again at each call, and one ran loops to their end. So is the rule about pairs: a list of `n` copies of a record with eight entries took 18 steps for each copy instead of 4. [RandomPrograms.lean](../../FeijoaTests/RandomPrograms.lean) compares random programs before and after the passes, and the tests run a few of each kind. The worst of 6,297 runs took 548 steps instead of 428, which is the cost of setting a loop up. With either condition for loops taken out, it finds a program that takes over 15 times the steps, and the tests check that it does. `tests/steps.py` has an example for each of the three.

**What it gives.** With `n` as an input, a sum of 100,000 squares takes 0.006 s, and an ordinary Lean loop takes 0.005 s. A search for a repeated value among 10,000 takes 1.1 s for numbers and 2.5 s for elements of `Fin`, against 0.27 s and 0.35 s for ordinary programs. These are native programs, compiled with `leanc -O3` ([measurements](../research-log/2026-12-31-fin-loops.md)). The steps that `--steps` counts are 50 for each element of the sum and about 115 for each comparison of the search, for every `n` that we tried. `tests/steps.py` fails if they grow faster.

**What it does not do.** A recursion that changes an argument at each step stays a fold to functions, as [above](#folds-over-nat-568). A function that counts up from 0, such as the library's `finnat_to_fin`, still takes a step for each number below its argument. One that goes down from `n`, such as `fin_of_nat n k`, begins at `k` and stops there.

#### Deeply nested programs (#617, #632, #661)

**The problem.** When the extractor cannot lower `f u` or the body of a `let`, it evaluates and tries again. Each function around that place then tries twice or more, so the work was multiplied by two to seven at each level. A chain of 12 plain functions around a sum over a `Fin 3` took 18 s to extract, and one around a call that is refused took over 20 s. A chain of 7 functions that pass on a path argument took 15 s.

**What the extractor does.** It keeps one table of what failed, for the whole search (`Search`). [The search for a translation](extraction-search.md) has the design, the bound on the number of attempts and the measurements. The rules are:

- **A term that failed is not tried again** (`Failed.why?`), wherever in the program it failed. What fails does not depend on variables that the term does not use, or on their place in the context. So two terms count as the same if they have the same `Problem`: the term, the type that is asked for, and the types of the variables that these use, with the variables numbered again in order. Without that, a chain that passes `succ n` on failed again in each new context, and its time was still exponential or a high power of the depth.
- **Every kind of failure counts.** When only those counted that evaluating can repair, a chain of 40 `let`s that ends in an unsupported `emptyRec` still took over 8 s.
- **A function whose body failed is not tried again** (`Search.consts`), because its body does not depend on the place of the call.
- **A call whose types do not fit** is remembered too (`Search.misfits`). Its function and its argument can both be translated, but not the call, and this is found only after both were translated.
- **A term is not remembered if it has 65,536 nodes or more** (`Problem.room`), written out with the types of its variables. After 1,000 failures that could not be remembered (`Search.maxMissed`), extraction ends with `EXTRACT_GAVE_UP`. No program in `lib/` or `examples/` has even one.
- **A value that is itself unknown is not put in** (`isUnknown`): what is stuck on one variable stays stuck on another. So a `let` with such a value is not tried a second time, unless an error about types could need the value (`isStuckLet`).
- **The value of a `let` is lowered after the body,** and so is the argument of a call. If the body has to be evaluated with the value, the program does not compute it separately. So a program is accepted also if the value cannot be lowered and the evaluated body does not need it.

To find a term in the table, three things are compared, and each only if the one before agrees:

1. a number for the function that is called and the kinds of its arguments (`shapeDigit`). It reads at most 64 nodes, on one path of the term, and most lookups end here. The extractor looks up every part of a term, so this step needs a limit that does not depend on the term. When it followed its path to the end, a chain of 20,000 successors took 2.1 s to extract instead of 0.1 s. A path of 64 nodes holds a call with 63 arguments. A longer one could only tell apart terms that agree that far, and for those the next step does it;
2. a hash of the term and the expected type, in which all free variables count as the same (`problemKey`). The failed terms are in a tree (`FailedTerms`) that is searched by it;
3. the `Problem` itself.

How many different terms fail depends on the chain. Where each level passes `succ n` on, a function deep in a chain is tried with `succ n`, with `succ (succ n)` and so on, so the number grows with the square of the depth, and with two such arguments nearly with the cube ([#679](https://github.com/d2b4/feijoa/issues/679)). The times below grow a little faster than that, because the terms get longer too.

"Before" is `main` without this change and without the [one above](#arguments-computed-once-593). The times are processor time, once each, with 0.05 s for the start of the program and reading the library.

| Program | Before | Now, 40 levels | Now, deeper |
| --- | --- | --- | --- |
| a chain of `fibstep (P (succ n))` around a path argument, extracted | 14.7 s at 7 levels, over 20 s at 8 | 0.1 s | 0.6 s at 160 |
| the same, refused | over 20 s at 7 | 0.1 s | 0.8 s at 160, and 2.2 s for its `fst` |
| a chain of `let`s whose value is a pair, both parts used twice, extracted | over 20 s at 20 | 0.1 s | 0.4 s at 120 |
| the same, refused | over 20 s at 20 | 0.1 s, and 0.2 s for its `fst` | 0.4 s and 3.7 s at 120 |
| functions that pass `succ n` on to a sum over `Fin n`, extracted | over 20 s at 12 | 0.5 s | 6.9 s and 0.75 GB at 80 |
| functions that pass `succ n` and `succ m` on to it, extracted | over 20 s at 12 | 1.6 s | 18 s and 1.5 GB at 80 |
| the same around a call that is refused | over 20 s at 12 | 0.7 s | 7.3 s and 0.8 GB at 80 |

Between 160 and 180 levels the first chain reaches the default limit on the depth and is refused with `OUT_OF_FUEL` after 0.1 s. With `--fuel 4096`, 320 levels take 2.9 s.

**What is proved.** `lowerTm_sound` holds for every table. What is remembered can only turn an attempt into an error, and the theorems speak about successful extraction. A body that is lowered with the value in place of the variable is a case that the theorem had before, and it says nothing about lowering the value. [The note on the search](extraction-search.md#what-is-proved) lists what is proved about the table: it finds exactly the terms that are in it, no term is in it twice, the number of attempts is bounded by the parts of the result and the different failures, and a lookup has a bound that does not depend on the size of the term. That not too much is refused is tested: `tests/extraction.sh` has 40 levels of each of these shapes, refused and accepted, with a limit on the time. For the chains around a path argument it also compares 40 levels with 120 or 160: the time may grow at most with the cube of the depth.

**Alternatives.** *After 1,000 failures, start again with a second way to search, which first puts in the values of all `let`s.* An earlier version of this change did this, because it compared terms with their whole context, and so did not find most of them again when an argument changes at each level. The second way does not keep a value shared inside the search, and at 40 levels some of these chains still took over 8 s. With the variables numbered again none of them does, and one way is simpler than two. *Search the failed terms by the first levels of the term instead of a hash.* The version before this one did. All calls of a chain begin alike, so each lookup compared a term with many others: the first chain took 0.2 s at 40 levels and 18 to 25 s at 160. The shape is now only a first test, before the hash. *Put all arguments of a failed function in at once,* to have fewer terms with two arguments. A trial saved a third of the time at 80 levels, not enough for a second rule. *Store with a term that ran out of depth how much was left, and try it again where more is left.* A trial of this accepted a little more. But each shorter way to a term has a little more depth left, so the terms were tried again and again: at 320 levels the chain of `let`s took over 60 s, where it is now refused after 0.1 s with a message that names `--fuel`. The [proposal](finite-types-in-programs.md#the-alternatives) weighs a limit on attempts, recording in each error which values could help, and lowering a `let` with its value at hand. More are in [the note on the search](extraction-search.md#the-alternatives).

**What it does not do.** Where a value has to be put in and is used twice, the evaluated term has two copies of it, and a chain of such levels doubles the time with each one ([#636](https://github.com/d2b4/feijoa/issues/636)). These shapes do this:

- nested `let`s as in `let y := add x x in`, around a type that depends on the last one: 0.2 s at 16 levels and 3 s at 20. If the program is refused, it is 7 s and 1.6 GB at 20. The evaluator that computes each argument once ([ADR-36](../decisions/adr-36-shared-evaluation.md)) came later and takes about twice as long for this shape;
- the refused `fst` of a chain with `fibstep (P (mul n n))` around a path argument: 0.2 s and 107 MB at 20 levels, 0.4 s and 365 MB at 22. Extracting this chain takes 0.1 s at 40.

A function that is called in two branches is written out in both, whether or not a part of it fails, so the program doubles with each function of such a chain ([#664](https://github.com/d2b4/feijoa/issues/664)). A `match` on a boolean with the chain in both branches around a path argument takes 0.2 s at 10 levels and 2.2 s, with 6.8 MB of text, at 14. If it is refused, it takes 0.4 s at 80.

A term that ran out of depth is not tried again either, also where a shorter way to it would have left more. So a program close to the limit can be refused with `OUT_OF_FUEL` although one way through it fits. A higher `--fuel` helps.

#### Reading and printing long numbers (#586)

**The problem.** A program reads its arguments and prints its result in decimal. One digit at a time, each digit multiplies or divides the whole number, so the time grows with the square of the number of digits. A number of 211,275 digits took 15 s to read and print.

**The design.** `encodeNatChars` and `decodeNatPrefix` in `Runtime.lean` work on blocks of 16 digits, which fit a machine word. To print a longer number, `encodeSplit` divides by a power of ten near its middle and prints the two halves, the lower one with zeros in front. To read one, `digitsValueFast` joins neighbouring blocks until one number is left. The same number now takes 0.06 s. Short numbers take the same path as before: a list of a million numbers below a million takes 0.67 s, where it took 0.63 s.

**What is proved.** `encodeNatChars_eq` and `decodeNatBlocks_eq` (`Codec.lean`, `[propext, Quot.sound]`) say that both directions agree with one digit at a time. The round-trip theorems below keep their statements.

**What others do.** These are Algorithms 1.25 and 1.26 of [Brent and Zimmermann](../bibliography.md#brent-and-zimmermann-2010), the usual way to convert between bases in time close to that of a multiplication. Lean's own `Nat.repr` still divides by ten once for each digit of a large number, so calling it would not have helped.

**Alternatives.** Larger blocks alone would divide the time by about 16 and leave it quadratic. Calling GMP's own conversion would need C code that no theorem covers.

### Stage 3: Dual-mode Lean emission & exact trust boundary (`Feijoa/Extract/EmitLean.lean`)

`EmitLean.lean` emits identical `def exported` and `def main` bodies in two modes. The emitted `main` is one line, `Feijoa.Extract.exportedMain exportSig exported args`, which calls the wrapper defined once in `Runtime.lean` (#411). Its pure step, `runExportedChars` (decode the arguments, `evalArgs`, encode the result), is the function `feijoa extract --run` calls through `CLI.evalExtracted`; `runExportedChars_ok` and `runExportedChars_error` (`Feijoa/Extract/RunExported.lean`, within `[propext]`) state what it returns, so `CLI.runExtracted_ok` and the two theorems of #386 describe the step every native program runs. Trusted around that step: `exportedMain`'s `IO` (reading the argument or standard input, printing, the exit code), the printed text of `exportSig`, which must denote the `ExportSig` of `prog`, and the Lean compiler. `tests/extraction.sh` checks that no emitted file names the three steps outside the embedded runtime and that its `main` is the one-line call, with two negative controls.

1. **Standalone zero-import emission (default):** Emits a self-contained `.lean` file embedding the zero-import verified module [`Feijoa/Extract/Runtime.lean`](../../Feijoa/Extract/Runtime.lean) **verbatim at compile time** (`standaloneRuntimePrelude := (include_str "Runtime.lean") ++ "\n"`), eliminating manual prelude string duplication by construction: `CoreIR.lean` and `Codec.lean` import `Feijoa.Extract.Runtime` and prove all fold and strict-JSON codec theorems directly about those exact definitions (`tests/extraction.sh` additionally checks zero-import compilation of `Runtime.lean`, byte-for-byte identity with `standaloneRuntimePrelude`, and sibling-namespace parity across all 6 `DataTy`s). The wrapper catches `IO.Error` on stdin reads (e.g., invalid UTF-8 → exit `1` with `feijoa-extracted: input error:`), and compiles with `unset LEAN_PATH LEAN_SRC_PATH && lean -c && leanc` into a relocatable native binary.
2. **Verification-mode emission (`--verify`):** Emits `import Feijoa.Extract.CoreIR` + `import Feijoa.Extract.Codec` + `import Feijoa.Extract.KernelRfl`, both `def exported` and `def exportedIR`, and `theorem exported_matches_ir : exported = Feijoa.Extract.IRExpr.eval exportedIR () := by kernel_rfl`. [`kernel_rfl`](../../Feijoa/Extract/KernelRfl.lean) hands `Eq.refl exported` to the kernel without the elaborator's `isDefEq`, which exceeded the default heartbeats on entries that compute through the `Q` quotient (#261); the kernel still checks the equation, so a mismatch fails there.
   - **What `--verify` certifies:** Checking this file with `lean` ([recipe](../testing.md#3-standalone-compilation--native-verification-recipe)) verifies that the printed Lean term `exported` evaluates identically to the printed `CoreIR` term `exportedIR`, catching syntax, precedence, or binder-shadowing bugs in `emitIRExpr` relative to `emitIRExprAST`.
   - **What remains in the emitter TCB:** While `extractSurfaceFromFiles_sound` binds `out.leanSource = emitLeanModuleWith ... verify out.prog` for the requested qualified entry and standalone mode embeds the exact verified `Runtime.lean` source verbatim, both `exported` and `exportedIR` are still printed from the same in-memory `prog.ir` inside `emitLeanModuleWith`. An independent Lean-kernel source-replay check (`--verify-replay` re-running `extractSurfaceFromFiles` by `rfl` on `.fj` source) was evaluated in Phase 11 and intentionally not added: Lean's uncompiled kernel reducer takes seconds even on 2-declaration `NatAdd.fj` and minutes on multi-module cubical libraries (tracked separately under Issue #54). Consequently, **source-to-`CoreIR` (`extract_sound` / `extractToIR_sound_erased` / `Feijoa.Bridge.extractSurfaceCharModules_semantic_adequacy`) is the strongest proved extraction guarantee**, while using a standalone binary adds trust in the expression printer (`emitIRExpr`), the printed `exportSig`, the `IO` in `exportedMain`, `lean -c`/`leanc`, and the OS runtime. [native-tcb.md](native-tcb.md) compares routes to shrink this (#208). `feijoa extract --run` (#216) evaluates the entry inside `feijoa` with `IRExpr.eval` instead, so a run that way trusts none of the per-program printer, elaboration or compilation steps, only the `feijoa` binary and its unproved I/O (`CLI.runExtracted_ok`).

## Proof erasure policy & caller obligations (`F1`–`F6b`)

Object-level HoTT propositions (`isProp P := Π x y : P, PathP (_. P) x y`) express path-connectedness, **not** an automatic compiler erasure rule. Erasing an argument, pair field, or `coe` is permitted only when justified by a proved soundness lemma against our logical relation `ExtRel S A t e v` (implemented via `EShape`-indexed `ExtRelSh`):

1. **`PathP` & `Id` erasure and verified caller-obligation metadata (`F1`–`F6b`, `M4.7b`/`M6.12` verified):** `eraseCoreShape` computes the decoded `EShape` on the evaluated entry type `A'` (`extEntryTy`), stripping `PathP` and Swan `Id` witnesses from `Σ` pairs (e.g., `certAdd`, `certAddComm`, `certIdAdd`) and dropping `PathP`/`Id` parameters from `Π` types (e.g., `transportCert`) when no live cubical `papp`/`idRec` observes them. `ExtractedProg.hasErasedInputPreconds := shape.hasErasedInput` derives caller-obligation metadata from that exact decoded shape (so `El (cPi ...)` and direct `Pi` spellings agree, nested `.piDrop` inside returned `Sigma`s is flagged, and `El (cBool 0) -> Bool` is not false-flagged), and **`extractToIRWith_noPreconds_sound`** (threaded into `extractSurfaceFromFiles_sound`) proves its meaning:
   - *Verified zero-precondition exports (`hasErasedInputPreconds = false`, header `erased-input-preconditions: none`):* `add`, `certAdd`, `certAddComm`, `negByUA`, `negByUARev`, `natAddViaParity`, `dynUA`, `ListOps.*`, `Circle.wind*`, `Surface.Identity.certIdAdd`/`certIdNotByUA`, and `El`-decoded equivalents (`boolIdIndirect`, `boolIdCode`). By `extractToIRWith_noPreconds_sound`, **every** valid runtime JSON input tuple applies via `ApplyNoPrecond` with zero caller proof obligations and matches `CoreIR` via `ExtRelSh`.
   - *Erased-precondition exports (`hasErasedInputPreconds = true`, header `erased-input-preconditions: yes`):* `transportCert`, `Review.direct`, `Review.indirect` (`El (cPi ...)`), and `Review.sneaky` (nested `.piDrop` inside `Sigma`). Warns that the runtime JSON interface cannot check erased proof arguments; callers remain responsible for supplying inputs for which those proofs exist.
2. **Dependent `coe`/refutable-tube erasure (`F2`–`F6b` verified):** `com_refutable_extRelSh` proves that every `com`/`fhcom` with `isRefutable0 φ = true` preserves `ExtRelSh` identically at the shape of its type line. The extractor uses it where a program keeps the same shape at both ends of the line (`isFixedLine A'`, and `sameFin` for finite types). It refuses a line `El (p @ i)` with an unknown path `p`, whose ends can be known types—erasing both constant-type and dependent-type `F2` `coe` at zero runtime cost without equality reflection, while `F3` universe/`Glue` lines (`El (ua e @ i)`) reduce through `comGlueReduct` / `comPiReduct` / `comSigmaReduct` / `comUReduct` so computational univalence is preserved faithfully.
3. **General parametricity / `isProp` erasure (v2+):** Dropping arbitrary non-`PathP`/non-`Id` `isProp` fields remains deferred until justified by a parametricity proof.

### `Empty`, refutations and decisions (#410)

`eraseShape` maps `Empty` to `.erased`, as it does `PathP`, so a refutation `A -> Empty` erases completely and a decision `Sum P (P -> Empty)` lowers to `IRTy.sum T .unit`, where `T` is `P`'s erasure, or `.unit` when `P` is a path: one bit. Until #410 a syntactic check refused every type that mentioned `Empty` outside a `PathP`, which blocked every entry that computes through `int_dec_paths` and other decision procedures. The four questions #410 set:

- **`ExtRel` at `Empty` and `A -> Empty`.** Both get the `.erased` shape, whose relation is `HasType S [] .nil t A` and nothing more. The relation is not empty at `Empty`. It does not need to be, because no lowered program inspects a value of type `Empty`: an `emptyRec` whose motive erases is erased with the rest of its term, and any other becomes a default value that no run reaches (next point). The fundamental lemma (`lowerTm_sound`, `lowerRes_ir_extRelSh`) never used the check. Removing it removed hypotheses from private lemmas in `Feijoa/Extract/Residualize/Entry.lean`, and `dataTy_eq_of_noErased` now rules `Empty` out through `hasErased`. No statement among `extractToIRWith_sound_erased`, `extract_sound`, `extractToIRWith_noPreconds_sound`, `CLI.extractSurfaceFromFiles_sound` and the `Bridge` adequacy theorems changed its text, and the definitions they mention (`ExtRel`, `Rep`, `ApplyNoPrecond`, `EShape.hasErasedInput`) were unchanged by that change. The extractor accepts more programs and states the same guarantee about each.
- **A value taken from an element of `Empty`.** The case `n = 0` of most functions on `Fin n` is an `emptyRec` with runtime data. It becomes a default value of the result's type (`dflt`), and no run reaches it, because `Empty` has no closed element. A caller can see the default value only by giving the program an input that no closed term has: `left : Sum Nat Empty -> Nat` prints 0 for `[{"inr": null}]`, and its header warns of such inputs (next points). The proof uses the model's consistency theorem, so `Residualize/Sound.lean` imports it ([ADR-35](../decisions/adr-35-finite-types-as-numbers.md)). An axiom could give `Empty` an element. So in a file that declares or imports an axiom (`Sig.hasAxiom`), such an `emptyRec` fails with `UNSUPPORTED_EMPTY_TYPE`, also under `--allow-erased-assumptions`, where the axiom may be reached only through erased positions.
- **What an entry still may not do.** An entry of type `Empty` or `A -> Empty` erases completely and fails with `ERASED_EXPORT_TYPE`, as a pure `PathP` entry does. `Empty` in a data position of an output, as in `Sum Nat Empty`, encodes that side as `unit`, exactly as `Sum Nat (PathP ...)` does.
- **What the caller must supply.** An input whose type is `Empty` or contains it, such as `A -> Empty` or `Sum Nat Empty`, has an erased component, so `EShape.hasErasedInput` is true and the header and `--json` report `erased-input-preconditions: yes`, as for a `PathP` input. The runtime cannot check that a refutation exists, and the result is proved only for arguments for which one does.
- **Alternatives.** (a) A library workaround: a `Bool`-valued decision next to each `Sum`-valued one, with a proof that the two agree. That costs a second definition and an agreement lemma per decision procedure, and a rewrite of every caller and of the caller's proofs, as for `frac_eqb` on `int_dec_paths`, and later for the `DecidablePseudoOrder` and `CutsBoxDecide` ports (#405). (b) A new `EShape` whose relation is `False` at `Empty`, which would make `emptyRec` lowerable without the consistency theorem. Refutations would then be live, so their bodies would have to lower. `int_dec_paths` builds its refutations from `intEncode`, a `coe` whose type line is stuck on `p @ i` for a path variable `p`, which lowering refuses as `LIVE_CUBICAL_OP`. (b) would also touch every case analysis on `EShape`. It was reasoned through, not built.

**Decision:** erase `Empty`, and lower a live `emptyRec` to a default value where no axiom is declared. Until ADR-35 the second half was refused. The condition for changing that was a library entry that needs it, and the library's functions on `Fin n` do. No extraction theorem got a consistency hypothesis, because consistency is proved. Evidence for the first half: [research log, 2026-12-20](../research-log/2026-12-20-empty-erased-decisions-extract.md).

### Types and proofs by recursion are left out (ADR-35)

**The problem.** A proof of `leq n m` has a type that is a recursion on `n`. With `n` unknown that type cannot be evaluated, so a function that takes such a proof was refused with `LIVE_CUBICAL_OP`, although the program never looks at the proof. The same happened to a recursion that takes a type or a family of types. An example is the library's search `decidable_sigma_fin n P`, which calls itself with another family `P`.

**What the extractor does.** `isShaped A` says whether erasure can read off what a program keeps of a value of type `A`, with `A` as it stands. Three kinds of type are now read without evaluating them:

- **a universe:** a type passed as an argument is dropped;
- **a type argument or a part of one** (`isVarHeaded`): its elements are dropped;
- **a proof whose type is a recursion or a case split,** in one of two ways (`proofForm`):
  - if every case is `Empty`, a path, an identity type, a type argument, or a function into such a type, a pair of two or a recursion again, a program keeps nothing;
  - if every case is `Empty` or `Unit`, or such a type again, as in `leq n m`, a program keeps the unit value. A pair counts too if one of its parts is left out.

**A function on types is unfolded first, as before.** What a program keeps of an element of an unknown type `A` is nothing, and of an element of the type that is put for `A` it may be a number. So `eraseTermTy` refuses to translate a function whose type holds a universe (`holdsType`), and the extractor unfolds it. Only a recursion or a case split on an unknown value cannot be unfolded, so there the types are left out (`typesUnknown`). If such a recursion is then used at a type whose elements a program has to keep, such as `Nat`, the program is refused with `LIVE_CUBICAL_OP`, as before. To try the unknown type first for every function doubled the work at each level ([what we tried](../research-log/2026-12-31-parts-left-out.md#the-type-has-to-be-known-first)).

**A proof has one form everywhere.** `leq n m` is read as "the unit value" (the shape `proof`), and `leq 0 m` evaluates to `Unit`, whose value a program holds as well. So a function that is made for an unknown `n` takes the values that others make for a known one, with nothing to convert. The program never computes such a proof: wherever one is expected, it gets the unit value (`EShape.isUnit`). The same holds for any term of type `Unit`. What a program leaves out in a part of a sum or an item of a list is held as the unit value there, so it agrees with a proof too. `EShape.agrees` checks this, and `ExtRelSh.agrees` proves it.

**The type of an entry follows the old rule.** It is evaluated first. Then every part must be plain data, a function, a path or an identity type (`isF2Skeleton`), because callers read it.

**What is proved.** `lowerTmWith_sound` says as before that a term is related to its program's value. The relation at the shapes `erased` and `proof` promises only that the term is well typed, and more types have these shapes now. That a type has the same shape at both ends of a line, or under other variables, rests on `isKeptCode_dsubst` and `isKeptCode_tren`.

**What it costs.** Each of these questions takes a number of steps that is linear in the size of the type (`isShaped_steps_le` and the others in `Feijoa/Cost/LeftOut.lean`). Finding a conversion takes at most quadratically many steps in the size of the two shapes (`EShape.recast_steps_le`).

**Alternatives.** *Ask the author to mark proofs as irrelevant,* as Agda and Rocq's `SProp` do. That needs a rule in the kernel. *Hold a proof as a value of an unknown type,* as Lean does. Every value of `CoreIR` has a type, and the proofs use it.

**What it does not do.** A type by recursion that holds data in some case, such as vectors, stays refused for an unknown number. `Fin n` is the exception ([next section](#an-element-of-fin-n-is-a-number-adr-35)). So does a proof type that fits neither of the two ways: one with both `Unit` and a path among its cases, a recursion with a pair of two unit values such as `Unit * P k`, or a function into a type with `Unit` among its cases. Two more kinds stay refused, although a program could treat their proofs in one of the two ways. A case that names another definition is not read, as in `succ k => A k`, even if `A k` is `Unit`: `proofForm` looks at the type as it stands and unfolds nothing. And where some case is `Unit`, a pair counts only if the part that is left out is a path or another type without a recursion or a case split on a number or a list. Written with such a recursion, as in `(match k with zero => Path Nat 0 0 | succ j => Path Nat j j end) * Unit`, it is refused.

### An element of `Fin n` is a number (ADR-35)

`Fin n` is defined by recursion: `Empty` for zero, and `Sum (Fin k) Unit` for the successor of `k`. A program holds an element of it as a number below `n`, so the program needs no list of the cases and `n` may be an input. [Running Programs over Finite Types](finite-types-in-programs.md) has the reasons and the alternatives.

| In the source | In the program |
| --- | --- |
| `inl x : Fin (succ k)` | the number of `x` |
| `inr tt : Fin (succ k)` | `k` |
| a case split on `x : Fin (succ k)` | the second case if `x` is `k`, otherwise the first with `x` unchanged (`finCase`) |
| any `x : Fin 0` | 0, in code that no run reaches |

**How the type is found.** `finIndex?` compares the type with the recursion above and returns `i` for `Fin i`. It looks at the definition and not at the name, so an author's own copy counts. For a function applied to `i`, `exposeFin` evaluates the function's body with a variable for `i`. Evaluating `Fin 1000` itself would give a sum of 1,000 types. It looks only at functions whose argument type is written as `Nat` or as a name (`canBeNat`), because evaluating the argument types of all functions into types took a third of the time to extract a service.

**One type must always be held in one way.** `Fin 1` evaluates to `Sum Empty Unit`, whose elements could also be held as a sum. So `foldFin` writes `Sum Empty Unit` as `Fin 1` and `Sum (Fin i) Unit` as `Fin (succ i)` wherever `extNormTy` meets them.

**A transport keeps the number** if each `Fin i` in the type line has the same `i` at every point (`sameFin`), as in `coe (i. Sum Nat (Fin 1)) 0 1 x`. If the numbers differ as they are written, `extNormLine` evaluates them first (`evalFins`). So a transport along `Fin (p @ i)` is extracted when `p` is a path between two known numbers. If `p` is a proof of `m = n` for inputs `m` and `n`, the number `p @ i` does not evaluate, and the program is refused with `LIVE_CUBICAL_OP`, as before.

**When it is off.** The parameter `fin` of `lowerTmWith` is false in two cases, and the extractor then works as before:

- **The file declares or imports an axiom** (`Sig.hasAxiom`). An axiom could make two of these types equal, or give `Fin 0` an element, and the number would then mean nothing.
- **The entry's own type mentions such a type,** as in `Fin 3 -> Nat`. Callers read and write a sum there, as JSON. `Option Empty` is such a type too, because `Sum Empty Unit` is `Fin 1`. So with an argument of that type, a program that uses `Fin n` for an input `n` is still refused.

**What is proved.** `EShape.fin` is the shape. `ExtRelSh` relates a term `t` of type `A` to the number `v` when, for some `n`, `A` equals `Fin n`, `v < n`, and `t` equals the element that has `v` elements before it (`finVal n v`). Only one `n` is possible: `finCl_inj` proves that `Fin n = Fin m` gives `n = m` if `Empty` has no closed element, which is the model's consistency theorem.

**What Feijoa promises about a program stays the same.** The numbers are inside only. `ExtRel`, the relation in the theorems about extracted programs, excludes this case (`EShape.hasFin`), as it does proofs (`EShape.hasProof`), and so does `EShape.hasErasedInput` in the theorem about programs without conditions on their inputs. Without that, the theorems would also allow a program of type `Fin 3` that returns a number.

#### One type in two forms

**The problem.** A type argument can stand for a type whose values a program holds. The library's search `decidable_sigma_fin n P` calls itself with another family `P` at each step, so it has to be translated for an unknown `P`, and gives a number without the proof. Used with `leq m` for `P`, its result should be a pair of a number and a unit value.

**What the extractor does.** The result of a function comes in the form that the function gives, which `LowerRes.sh` records. Where a pair or a sum is used in the other form, `EShape.recast` gives the program that converts it: it takes the first part, or adds the unit value. A list or a function is not converted. If its two forms differ, the program is refused with `LIVE_CUBICAL_OP`, as before ADR-35.

**What is proved.**

- The converted value belongs to the same term (`EShape.recast_sound`).
- A conversion has no loop and no call, and its size is at most linear in the two shapes (`EShape.recast_loopFree`). So it takes the same time for a large value as for a small one, wherever it stands in a program.

**Why lists and functions are not converted.** An earlier version did both, and kept `leq n m` out of a program while it held `leq 0 m`. So the forms met at ordinary calls. A loop that passed a list of 100,000 numbers 1,000 times to a function on lists of numbers with a proof took 24 s, and 0.1 s with the extractor before that version ([log](../research-log/2026-12-31-parts-left-out.md#a-conversion-inside-a-loop)). Nothing in the source shows such a cost. A refusal is better, because the author sees it.

**Alternatives.**

- *Keep one form inside a program, and convert only where an entry is read and printed.* This is what happens for proofs now. The one form is the form that the entry's type shows, so there is nothing to convert at the entry either. It does not work for a type argument: the program for an unknown `P` holds nothing of its elements, and a `P` that stands for `Nat` needs them. To hold every value as one of an unknown type, as Lean does, would allow it, but every value of `CoreIR` has a type, and the proofs use it.
- *Leave out `Unit` everywhere.* Then no proof is held. But `Unit -> A` would be the same as `A`, and a program that delays work with such a function would do it at once. The JSON form of a pair with a `Unit` in it would change too.
- *Unfold the function where the forms differ.* A recursion on an unknown value cannot be unfolded, and that is the case that needs a conversion.
- *Hold one unit value for each type with a single value, such as `Unit * Unit`.* This would let more proofs through, and callers would see another JSON form for such pairs.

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
