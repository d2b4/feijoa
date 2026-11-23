# Program Extraction from a Cubical Theory

`Feijoa/Extract` compiles a checked Feijoa definition into a standalone executable artifact (or callable Lean module) whose runtime output preserves Feijoa's semantics for every valid input supplied **after** compilation.

This document specifies the export contract, the three-stage compilation pipeline (static cubical residualization → typed `CoreIR` → dual-mode Lean emission), the handling of proof erasure, caller obligations, and computational univalence (`transport` along `ua`), and the exact compiler-correctness theorems and TCB boundaries.

## Why extraction from cubical HoTT is non-trivial

Extracting from a cubical type theory faces two problems beyond ordinary MLTT/CIC extraction:

1. **Unbounded data vs. finite tabulation.** The `F0` prototype ([prototype.md](../prototype.md)) extracts unary Boolean functions by evaluating both inputs (`false`, `true`) at compile time into a 2-row `Table`. That cannot handle `Nat`, `List`, or trees, whose inputs arrive at runtime at arbitrary size.
2. **Proof-relevant paths and computational univalence.** In Lean or Rocq (`Prop`), equality proofs are irrelevant and always erased. In HoTT, paths carry computational data: `transport (i ↦ El (ua negEquiv @ i)) b` computes `not b` even though `Bool` is both the source and destination type! An extractor that blindly erases paths or `Glue` produces wrong answers; an extractor that preserves every cubical operation naively at runtime pays massive overhead.

Feijoa answers both problems with **static cubical residualization into a first-order-boundary typed IR (`CoreIR`)** backed by Lean soundness theorems (`extract_sound`, `extractToIR_sound_erased`), lowered to **standalone Lean code (with a `--verify` printed-form `rfl` check)**.

## The export contract

### Supported observable interfaces (v1)

An export names a closed checked declaration `f : A → B` (or multi-argument curried function `A₁ → … → Aₖ → B`) in a `CheckedSig`. Every exported input and output type must belong to the observable data grammar:

```text
DataTy ::= Unit | Bool | Nat | Pair DataTy DataTy | Sum DataTy DataTy | List DataTy
```

(Polymorphic and higher-order functions may be used freely *inside* `f`'s implementation; they are specialized or beta-reduced before reaching the host boundary. `List` enters the export grammar in `F4`; `Unit`, `Bool`, `Nat`, `Pair`, `Sum` enter in `F1`.)

### Representation relations and verified codecs

For each observable type `D : DataTy`, Feijoa defines:
- A Lean runtime type `HostTy D` (`Unit`, `Bool`, `Nat`, `HostTy A × HostTy B`, `HostTy A ⊕ HostTy B`, `List (HostTy A)`). Note that `Nat` keeps unbounded mathematical range (executed natively on Lean's GMP-backed `Nat`, never silently truncated to machine integers unless a bounded wrapper is explicitly proved).
- An inductive representation relation `Rep D (v_src : CoreVal) (v_host : HostTy D) : Prop`, defined structurally by constructors (`zero ↔ 0`, `succ n ↔ k + 1`, `true ↔ true`, etc.).
- Total JSON encoder/decoder functions `encodeJson D : HostTy D → Json` and `decodeJson D : Json → Except CodecError (HostTy D)` with a proved round-trip theorem:
  `decodeJson D (encodeJson D x) = .ok x` (and explicit rejection of malformed JSON or wrong tags).

### Export admissibility checks

Before compiling `entry`, `Feijoa.Extract` lowers `entry`'s body and rejects (with a structured diagnostic naming the offending declaration and dependency chain) if:
- **Transitive assumption in entry (including erased proof fields):** By default (`allowErasedAssumptions = false`), `Feijoa.CLI.extractFromFiles` rejects any entry whose checked declaration ledger `entryDecl.assumptions` is non-empty (`ENTRY_HAS_ASSUMPTIONS`), catching axioms appearing even inside erased `PathP` fields (such as `def witness : Sigma (s : Nat) * PathP (_. Nat) s (succ zero) := (zero, premise)`). Unrelated axioms elsewhere in the same module (e.g., `Conditional.clean` in the same file as `premise`) and separate classical theorems proved about an assumption-free `def` remain permitted. Passing `--allow-erased-assumptions` opts in to extracting erased-proof-assumption entries while still recording `assumptions` in the emitted header and `--json` metadata, and still rejecting any live computational reachability of an `axiom` (`DEPENDS_ON_AXIOM`).
- **Unimplemented assumption in live computation:** `entry` transitively reaches an `axiom` declaration during live lowering (`DEPENDS_ON_AXIOM`, rejected even under `--allow-erased-assumptions`).
- **Inaccessible opaque body:** `entry` calls an `opaque` declaration in live computation (`DEPENDS_ON_OPAQUE`).
- **Unsupported live cubical operation:** After static residualization, a `papp` on a variable, `abort`, or stuck `split`/`com`/`fhcom` (or in `F3`, `Glue`/`unglue`/`ua`) remains with no executable lowering rule (`LIVE_CUBICAL_OP`).

## Three-stage compilation pipeline

```mermaid
flowchart LR
    Checked["Checked Feijoa Core\n(f : A → B in CheckedSig)"]
    Resid["Stage 1: Static Cubical Residualizer\n(symbolic input x : A;\nnormalize PathP, com, Glue, ua,\ninline/specialize higher-order args)"]
    IR["Stage 2: Typed CoreIR\n(algebraic data, first-order defs,\nlet-sharing, match, structural rec;\nzero cubical primitives)"]
    Emit["Stage 3: Self-Certifying Lean Emitter\n(emits def exported +\nLean-checked agreement theorem +\nJSON CLI wrapper)"]
    Native["Pinned Lean 4 Compiler\n(lean -c + leanc → native binary)"]

    Checked --> Resid --> IR --> Emit --> Native
```

### Stage 1: Static cubical residualization (`Feijoa/Extract/Residualize.lean`, verified for `F1`–`F2`)

Given a checked closed export `entry` in signature `S` (`extractToIR fuel S entry`):
1. Erase the declared core type via `eraseCoreTy A` (stripping `PathP` arguments and `PathP` fields inside `Σ` types—so `Sigma (s : Nat) * PathP ...` erases to `Nat` and `Pi (p : PathP ...) -> B` drops `p`—while rejecting `Empty` with `UNSUPPORTED_EMPTY_TYPE` and pure-proof exports with `ERASED_EXPORT_TYPE`), and verify that the erased type matches a first-order curried `ExportSig` (`irTyToExportSig`).
2. Lower the body via structural fuel-bounded `lowerTm` (factored through non-recursive `lowerTmWith` so Lean compiles fast and kernel `rfl`/`decide` reduce directly):
   - Unfolds transparent `def` declarations (rejecting reachable `axiom` with `DEPENDS_ON_AXIOM` and reachable `opaque` with `DEPENDS_ON_OPAQUE`—while ignoring `axiom`/`opaque` occurrences inside erased `PathP` proofs or `com` type lines!).
   - Reduces statically determined cubical operations: `papp (plam body) r`, `split` under statically true faces (`extCofEval0`), `com`/`fhcom` endpoint-reflexivity (`r = r'`), `com`/`fhcom` true tube faces (`extCofEval0 φ`), and **all refutable-tube `com`/`fhcom` (`isRefutable0 φ = true`, including every `coe` over both constant and dependent `F2` type lines)** via strong induction on `tyMeasure A` (`com_refutable_extRel_aux`, strictly within `[propext, Quot.sound]` without equality reflection!).
   - Lowers `boolRec`, `natRec`, `sumRec`, `lam`/`app`, and `pair`/`fst`/`snd` into intrinsically typed `CoreIR`.
3. Any unreduced cubical operation (`papp` on a variable, `abort`, stuck `split`/`com`/`fhcom`) returns `.error (.liveCubicalOp chain)` (`LIVE_CUBICAL_OP`).
4. **Concrete `F3` Stage 1 extension (`M3.5`, graduating [PoC 6](../experiments/poc6-ua-extract.md)):**
   - Extend `eraseCoreTy` / `eraseTyOpt` to decode `El` codes (`El (cBool l) ↦ some .bool`, `El (cPi a b) ↦ ...`, `El (lift a) ↦ eraseCoreTy (El a)`, `El (cGlue φ t e b) ↦` `t` when `extCofEval0 φ` else `b`), while restricting `com_refutable_extRel` to type lines `A : Ty 1 n` whose erased type is dimension-invariant (`¬ mentionsElOfNonConst A` — never blindly erasing `coe` across `El (ua e @ i)`!).
   - Add symbolic weak-head reduction for `com` on `El (ua ... @ i)` / `Glue` via `comGlueReduct`, `unglue φ e (glue φ t a) ↦ a`, `unglue` under static `φ ↦ app (fst e) g`, and `glue` under static `φ ↦ t`.
   - Add `IRExpr.letIn` (ANF sharing) to `CoreIR.lean` and `EmitLean.lean` so nested `com_pi` + `com_glue` (such as `natAddViaUA`) stays at `1.00×` hand-written size without duplicating subexpressions.
   - Add opt-in `--lift-bool` mode to residualize finite `Bool`-driven universe paths (`if flag then ua idEquiv else ua negEquiv`) by hoisting `boolRec` around `com`, while rejecting unbounded `natRec`-driven universe paths with `.liveCubicalOp` in both modes.
   - **Hardened CLI export contract (`M2.6` verified):** `Feijoa.CLI.extractFromFiles` rejects non-empty `entryDecl.assumptions` by default (`ENTRY_HAS_ASSUMPTIONS`, opt-in `--allow-erased-assumptions`), emits entry name / assumption list / erased-input-precondition metadata in generated headers (`emitLeanModuleWith`) and `--json`, and proves the 7-clause `extractFromFiles_sound` binding `parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name)`, `allowErasedAssumptions = false → out.entryDecl.assumptions = []`, and `out.leanSource = emitLeanModuleWith ... verify out.prog`.

**Worked examples (verified in `F2` & decisive `F3` target):**
- **`F2` verified (`examples/NatPaths.fj`):** `certAddComm` constructs `(add m n, refl (add m n))` and transports it via **dependent `coe`** along the cubical proof `add_comm m n` to return `Sigma (s : Nat) * PathP (_. Nat) (add n m) s`. Stage 1 erases both `coe` and `PathP` (with zero erased input preconditions), yielding a zero-overhead `Nat → Nat → Nat` executable running `[500000, 1] -> 500001`.
- **`F3` decisive product target (cleared in PoC 6):** Source-authored `negByUA : Bool → Bool` transporting along `ua negEquiv` must flip **both** Boolean data bits (`true ↦ false`, `false ↦ true`)—impossible under `F2`'s dimension-invariant erasure because `El (ua negEquiv @ i)` carries real computation—checked with empty assumptions `[]`, proved to agree with `CoreIR` on both inputs, and executed natively on both.

### Stage 2: Typed intermediate language (`Feijoa/Extract/CoreIR.lean`, verified for `F1`–`F2`)

`CoreIR` is an intrinsically typed (`IRExpr : List IRTy → IRTy → Type`), strictly terminating functional language in Lean:

```text
IRTy   ::= unit | bool | nat | pair IRTy IRTy | sum IRTy IRTy | arr IRTy IRTy
         | list IRTy                              (* F4 *)
IRExpr ::= var m | unitLit | bLit b | nLit n | succ e
         | ite c t f
         | natFold z s n                          (* tail-recursive natFoldHost: O(1) stack in C *)
         | pair a b | fst p | snd p | inl a | inr b
         | sumCase u v s
         | lam body | app f u                     (* internal higher-order; first-order DataTy at export boundary *)
         | letIn e1 e2                            (* F3 ANF sharing *)
         | nil | cons h t | listFold z c l        (* F4 *)
```

Because `CoreIR` allows only structural folds (`natFold` backed by tail-recursive `natFoldLoop` / `natFoldHost`, and later `listFold`) and simply typed β-normalizing functions, **every well-typed `CoreIR` expression terminates on all inputs by structural recursion**, with a tiny total evaluator `IRExpr.eval`.

### Stage 3: Dual-mode Lean emission & exact trust boundary (`Feijoa/Extract/EmitLean.lean`)

`EmitLean.lean` emits identical `def exported` and `def main` bodies in two modes:

1. **Standalone zero-import emission (default):** Emits a self-contained `.lean` file inlining the tail-recursive `natFoldHost` and JSON codec prelude, compiled with `unset LEAN_PATH LEAN_SRC_PATH && lean -c && leanc` into a relocatable native binary.
2. **Verification-mode emission (`--verify`):** Emits `import Feijoa.Extract.CoreIR` + `import Feijoa.Extract.Codec`, both `def exported` and `def exportedIR`, and `theorem exported_matches_ir : exported = Feijoa.Extract.IRExpr.eval exportedIR () := rfl`.
   - **What `--verify` certifies:** Checking this file with `lake env lean` verifies that the printed Lean term `exported` evaluates identically to the printed `CoreIR` term `exportedIR`, catching syntax, precedence, or binder-shadowing bugs in `emitIRExpr` relative to `emitIRExprAST`.
   - **What remains in the emitter TCB:** While `extractFromFiles_sound` binds `out.leanSource = emitLeanModuleWith ... verify out.prog` for the requested qualified entry, both `exported` and `exportedIR` are still printed from the same in-memory `prog.ir` inside `emitLeanModuleWith`. Thus `exported_matches_ir` does **not** independently replay extraction from the `.fj` source file, nor does it check standalone mode's separate inlined runtime prelude. Consequently, **source-to-`CoreIR` (`extract_sound` / `extractToIR_sound_erased`) is the strongest proved extraction guarantee**, while using a standalone binary adds trust in the printer, the inlined prelude, `lean -c`/`leanc`, and the OS runtime.

## Proof erasure policy & caller obligations (`F1`–`F2`)

Object-level HoTT propositions (`isProp P := Π x y : P, PathP (_. P) x y`) express path-connectedness, **not** an automatic compiler erasure rule. Erasing an argument, pair field, or `coe` is permitted only when justified by a proved soundness lemma against our logical relation `ExtRel S A t e v`:

1. **`PathP` erasure & caller obligations (`F1`–`F2` verified):** `eraseTyOpt` erases `PathP` types to `none`, stripping `PathP` witnesses from `Σ` pairs (e.g., `certAdd`, `certAddComm`) and dropping `PathP` parameters from `Π` types (e.g., `transportCert`) when no live cubical `papp` observes them.
   - **Crucial distinction for certificate consumers (surfaced by `hasErasedInputPreconds` & `emitLeanModuleWith`):**
     - *Total data / erased-output-only exports* (`add`, `certAdd`, `certAddComm`): emitted with `erased-input-preconditions: none`; every valid JSON input satisfies the source specification directly.
     - *Erased-precondition exports* (`transportCert : Pi (x y : Nat) -> PathP (_. Nat) x y -> Sigma (n : Nat) * PathP (_. Nat) x n -> ...`): emitted with `erased-input-preconditions: yes` (and `"erasedInputPreconditions": true` in `--json`), warning that the runtime JSON interface (`[x, y, n]`) cannot check the erased proofs! Calling the binary on an in-domain triple `[10, 10, 10]` satisfies the source obligations (via reflexivity), whereas `[10, 20, 500000]` tests erasure mechanically on an out-of-domain input whose output carries no source-level equality claim without the missing proofs.
2. **Dependent `F2` `coe`/refutable-tube erasure (`F2` verified):** `com_refutable_extRel` proves that every `F2` `com`/`fhcom` with `isRefutable0 φ = true` preserves `ExtRel` identically—erasing both constant-type and dependent-type `coe` at zero runtime cost (valid only while runtime type erasure is invariant under dimension substitution, i.e., prior to `F3` universes + `Glue`).
3. **General parametricity / `isProp` erasure (v2+):** Dropping arbitrary non-`PathP` `isProp` fields remains deferred until justified by a parametricity proof.

## The extraction correctness theorems (`Feijoa/Audit.lean`, `[propext, Quot.sound]`)

Two extraction theorems plus two unbounded JSON codec round-trip theorems are pinned in [Feijoa/Audit.lean](../../Feijoa/Audit.lean):

1. **General proof-erased soundness (`Feijoa.Extract.extractToIR_sound_erased`):**
   Covers both direct `DataTy` functions and proof-carrying certified functions (`certAdd`, `transportCert`, `certAddComm`) via the free-index logical relation `ExtRel S A (.const entry) (some prog.sig.toIRTy) (prog.ir.eval ())`.
2. **Direct multi-argument `ExportSig` soundness (`Feijoa.Extract.extract_sound`):**
   Quantifies over **all** curried runtime inputs `(xs_host : HostArgs es.inputs)` and canonical source terms `(xs_src : SrcArgs es.inputs)` with `RepArgs xs_src xs_host`:
   ```lean
   ∃ (v_src : Tm 0 0),
     BigEval S es.output (applyArgs (.const entry) xs_src) v_src ∧
     TmEq S [] .nil (applyArgs (.const entry) xs_src) v_src es.output.toTy ∧
     Rep es.output v_src (evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host)
   ```
3. **Unbounded JSON codec round-trips (`Feijoa.Extract.Codec`):**
   `decodeJsonChars_encodeJsonChars` and `decodeArgsChars_encodeArgsChars` prove round-trip correctness over `List Char` for all 5 `DataTy`s (`Unit`, `Bool`, `Nat`, `Pair`, `Sum`) and arbitrary argument lists.
4. **Top-level CLI composition (`Feijoa.CLI.extractFromFiles_sound`, 7 clauses pinned in `Audit.lean`):**
   Connects raw `.fj` source files directly to `SigWf`, `out.entryDecl ∈ out.checkReport.decls`, `parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name)`, `out.checkReport.sig.lookup out.entryDecl.declId = some out.entryDecl.core`, `ExtRel` for `out.entryDecl` and `out.prog.ir`, `allowErasedAssumptions = false → out.entryDecl.assumptions = []`, and `out.leanSource = emitLeanModuleWith { entry, assumptions := out.assumptions, hasErasedInputPreconds := out.hasErasedInputPreconds } verify out.prog`.

Notice two essential properties of `extract_sound`:
- **No partial-correctness loophole:** Both source evaluation and target evaluation must terminate. Because `CoreIR.eval` is total by structural recursion, target termination holds unconditionally; source termination follows from Stage 1's soundness proof (every residualization step preserves Feijoa judgmental equality and `CoreIR` constructors correspond to canonical Feijoa values).
- **Transferring source theorems to extracted code:** If an author also proved an assumption-free Feijoa theorem `p : ∀ x : A, Spec x (f x)` and `Spec` respects `Rep A` / `Rep B` (via `Feijoa.Model` adequacy), `extract_sound` transfers `Spec` directly to `CoreIR.eval ir x_host` (and, subject to the Stage 3 emitter/runtime TCB above, to the compiled Lean `exported` binary).

### Alternative fallback backend (source-evaluator packaging)

If a future workload genuinely requires **dynamic (runtime-input-dependent) cubical transport or `Glue`**, Feijoa can optionally package the verified `Feijoa.Kernel` evaluator as an interpreter backend for that entry point—paying runtime interpretation cost while preserving the exact same `Rep A` / `Rep B` contract. In v1, static residualization + `CoreIR` is the primary backend, and live unresidualized cubical operations are diagnosed clearly at export time.
