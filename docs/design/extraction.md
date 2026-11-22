# Program Extraction from a Cubical Theory

`Feijoa/Extract` compiles a checked Feijoa definition into a standalone executable artifact (or callable Lean module) whose runtime output preserves Feijoa's semantics for every valid input supplied **after** compilation.

This document specifies the export contract, the three-stage compilation pipeline (static cubical residualization → typed `CoreIR` → self-certifying Lean emission), the handling of proof erasure and computational univalence (`transport` along `ua`), and the exact compiler-correctness theorem.

## Why extraction from cubical HoTT is non-trivial

Extracting from a cubical type theory faces two problems beyond ordinary MLTT/CIC extraction:

1. **Unbounded data vs. finite tabulation.** The `F0` prototype ([prototype.md](../prototype.md)) extracts unary Boolean functions by evaluating both inputs (`false`, `true`) at compile time into a 2-row `Table`. That cannot handle `Nat`, `List`, or trees, whose inputs arrive at runtime at arbitrary size.
2. **Proof-relevant paths and computational univalence.** In Lean or Rocq (`Prop`), equality proofs are irrelevant and always erased. In HoTT, paths carry computational data: `transport (i ↦ El (ua negEquiv @ i)) b` computes `not b` even though `Bool` is both the source and destination type! An extractor that blindly erases paths or `Glue` produces wrong answers; an extractor that preserves every cubical operation naively at runtime pays massive overhead.

Feijoa answers both problems with **static cubical residualization into a first-order typed IR (`CoreIR`)**, lowered to **executable Lean with self-certifying agreement proofs**.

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

Before compiling `entry`, `Feijoa.Extract` traverses the transitive dependency graph of `entry`'s body and rejects (with a structured diagnostic naming the offending declaration and dependency chain) if:
- **Unimplemented assumption:** `entry` transitively reaches any `axiom` declaration that enters its observable computation. *(A separate theorem about `entry` may use classical axioms such as excluded middle; that theorem stays inspectable alongside the export without blocking extraction of the assumption-free function!)*
- **Inaccessible opaque body:** `entry` calls an `opaque` declaration whose body is withheld by export policy.
- **Unsupported live cubical operation:** After static residualization, a `com`, `fhcom`, `Glue`, `unglue`, or `ua` redex remains stuck on a runtime input with no executable lowering rule (e.g., dynamically choosing a universe path based on runtime input in v1).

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

### Stage 1: Static cubical residualization (`Feijoa/Extract/Residualize.lean`)

Given a checked closed export `f : A → B`:
1. Introduce symbolic runtime input variables `x : A` (at cube dimension `d = 0`, face `Φ = ⊤`).
2. Partially evaluate `app f x` using a fuel-bounded symbolic evaluator that:
   - Unfolds transparent definitions (preserving `let`-sharing for non-trivial expressions to avoid exponential duplication);
   - Reduces all **statically determined** redexes: β-redexes, projections from pairs (`fst (pair a b) ↦ a`), `PathP` applications/endpoints, and **static `com` / `Glue` / `ua` redexes**;
   - Residualizes decisions (`boolRec`, `sumRec`) and structural recursion (`natRec`, `listRec`) that branch on symbolic runtime inputs into `CoreIR` constructs.
3. Verify that the resulting residual term contains **zero** unreduced cubical operations (`PathP`, `com`, `Glue`, `unglue`, `split`, `abort`) or axioms. If any remains, return `.error (.liveCubicalOp loc depChain)` with the exact dependency trace.

**Worked trace of computational univalence (`PoC 6` flagship):**
Suppose an author defines `negEquiv : Equiv Bool Bool`, constructs `negPath := ua negEquiv : PathP (_. U 0) cBool cBool`, and writes:
```text
def negByUA : Pi (b : Bool) -> Bool :=
  fun (b : Bool) => coe (i. El (negPath @ i)) 0 1 b
```
At extract time, Stage 1 applies `negByUA` to symbolic `x : Bool`. Because `negPath` does **not** depend on `x`, `coe` through `Glue` along `negEquiv` reduces symbolically to `negEquiv.toFun x`, which reduces to `boolRec (_. Bool) x false true`—pure `CoreIR` with **zero** cubical primitives left at runtime! The same mechanism handles static data-refinement transports such as `Nat ≃ BinNat`.

### Stage 2: Typed intermediate language (`Feijoa/Extract/CoreIR.lean`)

`CoreIR` is a small, first-order, strictly terminating functional language in Lean:

```text
IRTy   ::= Unit | Bool | Nat | Pair IRTy IRTy | Sum IRTy IRTy
         | List IRTy                              (* F4 *)
IRExpr ::= var idx | letVal e1 e2
         | tt | true | false | zero | succ e
         | pair e1 e2 | fst e | snd e | inl e | inr e
         | nil | cons e1 e2                       (* F4 *)
         | ite e eT eF
         | natFold eZ (k acc. eS) eN              (* structurally recursive *)
         | sumCase (x. eL) (y. eR) eS
         | listFold eNil (h t acc. eCons) eL      (* F4, structurally recursive *)
         | call fnId args                         (* acyclic first-order helper calls *)
```

Because `CoreIR` allows only structural folds (`natFold`, `listFold`) and acyclic helper calls, **every well-typed `CoreIR` program terminates on all inputs by structural induction**! `CoreIR` has a tiny total Lean evaluator `CoreIR.eval` whose termination proof is trivial.

### Stage 3: Self-certifying Lean emission (`Feijoa/Extract/EmitLean.lean`)

In the `F0` prototype, `Table.emitLean` prints a raw `String`, leaving string printing in the TCB. For `F1` onward, Feijoa upgrades emission in two steps:

1. **Direct Lean code emission:** Emit standalone, dependency-free Lean 4 code implementing each `CoreIR` definition (`def exported (x : HostTy A) : HostTy B := ...`) plus the JSON `main` launcher, compiled with `lean -c` and `leanc`.
2. **Self-certifying emission (`--emit lean --verify`, tested in PoC 4):** Optionally emit a companion `.lean` verification module containing:
   - the exact emitted `def exported`,
   - the compact `CoreIR` AST of the exported function, and
   - an automatically generated Lean proof (`theorem exported_matches_ir : ∀ x, exported x = CoreIR.eval ir x`) discharged structurally by `induction` + `rfl` / `simp`!
   When the pinned `lean` compiler checks that companion file before invoking `leanc`, **Lean's own kernel certifies that the string emitter introduced zero syntax, precedence, or shadowing bugs!**

## Proof erasure policy

Object-level HoTT propositions (`isProp P := Π x y : P, PathP (_. P) x y`) express path-connectedness, **not** an automatic compiler erasure rule. Erasing an argument or pair field is permitted only when justified by a proved soundness lemma:

1. **Syntactic reductions (v1):** Projections from constructed pairs (`fst (pair data proof) ↦ data`) and dead `let` bindings already reduce during Stage 1 residualization with no special erasure rule.
2. **Unused proof arguments (v1):** A parameter of an exported wrapper that is structurally unused in the residualized `CoreIR` body can be dropped with a trivial weakening lemma.
3. **General parametricity / relevance erasure (v2+):** Dropping a live proof-irrelevant field (e.g., erasing an `isProp` invariant inside a custom data structure) requires proving that any two well-typed inhabitants of the erased field yield equal observable `CoreIR` results in every permitted elimination context. Until proved, live fields are preserved or rejected.

## The extraction correctness theorem

Let `f : A → B` be a closed checked declaration in `CheckedSig` with observable `DataTy` types `A, B`. The extractor's principal theorem quantifies over **all inputs supplied after compilation**:

```lean
theorem extract_sound
    {S : CheckedSig} {f : DeclId} {A B : DataTy} {fuel : Nat} {ir : CoreIR.Prog A B}
    (hSig : SigWf S)
    (hEntry : HasExportType S f A B)
    (hExt : extractToIR fuel S f = .ok ir) :
    ∀ (x_host : HostTy A) (x_src : CoreTm),
      Rep A x_src x_host →
      ∃ (v_src : CoreVal),
        -- 1. Source evaluation terminates to a canonical value v_src,
        --    which is provably judgmentally equal to `app (const f) x_src` in Feijoa.Rules
        SourceEval S (app (const f) x_src) v_src ∧
        TmEq S · · · (app (const f) x_src) v_src.toTm B.toTy ∧
        -- 2. Target CoreIR evaluation terminates (total) and agrees with v_src via Rep B
        Rep B v_src (CoreIR.eval ir x_host)
```

Notice two essential properties of this statement:
- **No partial-correctness loophole:** Both source evaluation and target evaluation must terminate. Because `CoreIR.eval` is total by structural recursion, target termination holds unconditionally; source termination follows from Stage 1's soundness proof (every residualization step preserves Feijoa judgmental equality and `CoreIR` constructors correspond to canonical Feijoa values).
- **Transferring source theorems to extracted code:** If an author also proved a Feijoa theorem `p : ∀ x : A, Spec x (f x)` and `Spec` respects `Rep A` / `Rep B` (via `Feijoa.Model` adequacy), `extract_sound` transfers `Spec` directly to `CoreIR.eval ir x_host` (and via self-certifying emission to the compiled Lean `exported` function).

### Alternative fallback backend (source-evaluator packaging)

If a future workload genuinely requires **dynamic (runtime-input-dependent) cubical transport or `Glue`**, Feijoa can optionally package the verified `Feijoa.Kernel` evaluator as an interpreter backend for that entry point—paying runtime interpretation cost while preserving the exact same `Rep A` / `Rep B` contract. In v1, static residualization + `CoreIR` is the primary backend, and live unresidualized cubical operations are diagnosed clearly at export time.
