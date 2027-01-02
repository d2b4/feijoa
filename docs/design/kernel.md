# The Cubical Kernel

The kernel checks whether an explicit core declaration extends a checked signature. [`Feijoa/Rules`](../../Feijoa/Rules/) defines the judgments, and [`Feijoa/Kernel`](../../Feijoa/Kernel/) implements the algorithms that check them. The [rule sheet](rule-sheet.md) gives the mathematical notation.

**Soundness** means that acceptance implies a derivation under those rules. The checker can also reject a declaration or exhaust its recursion budget. Fuel exhaustion leaves the question of typability open.

**Completeness** has a narrower scope here. The annotated bidirectional results assume that the required comparisons succeed for some fuel. Whether the comparison algorithm recognizes every judgmental equality remains a [separate question](comparison-completeness.md).

The [surface grammar](surface-grammar.md) describes what authors write. The [file-checking theorems](correctness.md) relate that source to the declarations checked by the kernel. The [model](model.md) and [extractor](extraction.md) use the same declarative rules.

## Lean implementation constraints

Implementing a verified kernel in Lean 4 introduces three hard constraints that shape every data structure:

1. **No `partial` or `unsafe` definitions in the verified core (ADR-04).** Lean's kernel treats `partial def` as opaque, blocking proofs about it. All kernel algorithms—entailment, normalization, conversion, and bidirectional typechecking—must be total Lean functions using structural recursion, well-founded recursion, or an explicit `fuel : Nat` parameter.
2. **Explicit resource exhaustion.** Any fuel-bounded function returns an outcome that separates resource exhaustion from logical rejection:
   ```lean
   inductive CheckOutcome (α : Type) where
     | ok (val : α)
     | error (diag : KernelError)
     | outOfFuel (stage : FuelStage)
   ```
   A caller must never conflate `.outOfFuel` with `.error` (a type error) or `.ok` (acceptance).
3. **Constructive axiom budget (ADR-05).** Kernel proofs must not use `Classical.choice`, `sorryAx`, or `native_decide` (whose `_native` axioms trust the Lean compiler).

## Syntax and binder representation

Feijoa has **two distinct variable scopes** (`Ψ` of `d` dimensions, `Γ` of `n` terms) plus resolved global indices (`DeclId := Nat`) into `S`. Following [PoC 2](../experiments/poc2-binders.md), [PoC 5](../experiments/poc5-cubical-nbe.md), and [PoC 6](../experiments/poc6-ua-extract.md), mainline `Feijoa/Syntax/` uses **well-scoped de Bruijn indices (`Fin d`, `Fin n`)** ([ADR-06](../decisions.md#adr-06-binder-representation-in-core-syntax)):

- `Dim d`, `Cof d`, `Ty d n`, `Tm d n`, `FaceCtx d := List (Cof d)`, and `Ctx d n` enforce scope safety by construction with **zero dependent casts** across all `F1`–`F6b` syntax, rules, kernel, model, and extraction proofs.
- In `Rules` and `Model`, every weakening, exchange, and diagonal is a plain function `DSub k d := Fin d → Dim k` or `TSub d m n := Fin n → Tm d m` (never arithmetic `n + k`), avoiding Lean index-cast boilerplate. The kernel substitutes through the verified, closure-free `FastSubst` ([ADR-21](../decisions.md#adr-21-verified-zero-closure-substitution-and-direct-conversion-dispatch-d17), [fast-subst.md](fast-subst.md)), proved equal to `Subst`; its shift uses integer cutoffs, and equations proved by `rfl` pin its shape ([ADR-25](../decisions/adr-25-retire-monadtick.md)).
- Global declarations are referenced by resolved ordinal (`DeclId := Nat`) into `S`, never by unverified UTF-8 strings (keeping the core strictly within `[propext, Quot.sound]`, per ADR-05).
- `Feijoa/Syntax/SubstLaws.lean` proves `dsubst_id`, `dsubst_comp`, `tsubst_id`, `tsubst_dsubst_comm`, and `tsubst_comp` (all pinned in `Feijoa/Audit.lean`).

## Declarative specification (`Feijoa/Rules`)

`Feijoa/Rules` encodes the inductive relations of [rule-sheet.md](rule-sheet.md) (`SigWf`, `CtxWf`, `TyWf`, `HasType`, `TyEq`, `TmEq`) in Lean `Prop`.

Design rules learned from Loquat's `C1`–`C5`:
- **Include typing/well-formedness premises on β-rules and binder rules** (e.g., `T_lam` takes `TyWf ... A`; `E_fst_beta` takes typing of the pair). This lets renaming, weakening, and substitution hold directly by induction on derivations without first needing type-constructor injectivity.
- **Prove stability laws immediately after defining `Rules`:**
  1. Signature weakening (`S ⊆ S'`).
  2. Cofibration weakening & cut (`Φ' ⊢ Φ` in `F2+`).
  3. Dimension substitution stability (including diagonals).
  4. Term renaming and parallel term substitution stability.
  5. Presupposition (`HasType S Ψ Φ Γ t A → TyWf S Ψ Φ Γ A` once proved or included by construction).

## Face entailment (`Feijoa/Rules/CofDec.lean`, re-exported by `Feijoa/Kernel/Cof.lean`, verified in `F2`)

Cofibration entailment (`Ψ ∣ Φ ⊢ φ`, specified in `Feijoa/Rules/Cof.lean` and decided in `Feijoa/Rules/CofDec.lean` so both `Kernel` and `Extract` share one verified decider) is decided independently of term conversion, following Loquat's `CartesianInterval_Conj/Decision.v` and PoC 5A:

- Normalize formulas to disjunctive normal form (`cofNf`, `Rules/CofDec.lean`) of finite conjunctions of dimension equalities, eliminating `∀ i . φ` via `keep0`/`down0` freshness elimination.
- Decide entailment `entailsDec : (d : Nat) → FaceCtx d → Cof d → Bool` and interprovability `cofEqDec` via finite equation unification (`cofSolve`, using `if m = n` on `Fin` rather than `==` to stay strictly axiom-clean).
- **Verified & pinned in `Feijoa/Audit.lean` (`[propext, Quot.sound]`):** `entailsDec_sound`, `entailsDec_complete`, `models_iff_entails`, `cofEqDec_sound`, and `cofEqDec_complete`.
- Mandatory negative test in `FeijoaTests/Negative.lean`: `entailsDec 1 [] (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) = false` (rejects Boolean case-splitting on a generic dimension `i`).
- **Performance watchpoint:** Distributing conjunctions over disjunctions in `nf` and enumerating branch combinations can grow exponentially on wider independent face constraints; benchmark wider contexts before projecting small-library CLI timings (`3.5–23.3 ms`) to large `F3` libraries. Since #152, `entailsDec` no longer builds all `2^k` branches first: it searches them depth first and drops a branch as soon as its equations conflict (`entailsFast`). The worst case is still exponential.

## Fuel-bounded evaluation and conversion (`Feijoa/Kernel/{Eval,Conv}.lean`)

Conversion checking compares two well-typed types or terms in their current signature `S`, dimension scope `d`, face context `Φ`, and telescope `Γ`.

### Implemented `F1`–`F2` strategy
- **Face-aware weak-head reduction (`whnfTm`):** This is the specification. The program runs `Shared.whnfTm`, which applies the same rules, computes each argument once and is proved to give the same answers ([design](shared-evaluation.md)). It reduces β-redexes, `PathP` β and endpoint rules (`p @ 0 ↦ a₀`, `p @ 1 ↦ a₁` via typed `Γ` lookup), `split` under entailed faces, `com`/`fhcom` endpoint-reflexivity (`com_refl`, `Φ ⊢ r = r'`), tube face (`Φ ⊢ φ`), type-directed `Unit`/`Π`/`Σ`/`PathP` reduction, and discrete constructor-matching reduction (including inconsistent-tube `⊥` check for `coe` with `abort`). A side of a composition at `Bool`, `Nat`, `Sum` or `List` that is stuck on a disjunction `φ ∨ ψ` is reduced on each disjunct, and the results are joined when they have the same constructor (`whnfSideWith`); so `split [i = 0 -> 1 | i = 1 -> 1]`, as a side on `i = 0 ∨ i = 1`, computes as `1` does. This has two limits, so some derivable equations are still refused. Only a disjunction at the top of the face is taken apart, so `(i = 0 ∨ i = 1) ∧ j = 0` is not. And a face is tried only if it decides something in the stuck term that was undecided before (`faceUnsticks`), which is read from the term without unfolding definitions in it. Without the second limit, nested compositions tried their faces again at every level, in exponential time. The last way of `checkDecl` moves both limits ([below](#the-faces-of-a-side-517)). A composition that stays stuck is returned with its cap and side as they were written. If its type is a `Sum` or `List` that doesn't mention the dimension, it is returned as an `fhcom`, which is not evaluated: it has the same cap and side, so it would answer itself, and evaluating it doubled the time at each level of nesting ([#700](https://github.com/d2b4/feijoa/issues/700)). Transparent globals unfold lazily (head comparison with `unfoldConst = false` before δ-unfolding).
- **Face-splitting conversion (`convTy`, `convTm`) with face-context pruning:** Under cofibration hypotheses `Φ`, conversion decomposes `Φ` via `cofNf` into disjunctive equation conjunctions `C`, unifies each consistent branch (`faceSubsts`, the array-unifier search, equal to `cofSolve` on each branch `consistentChoices` keeps by `faceSubsts_eq`; applying `Γ.dsubst θ` and returning `.ok true` immediately on inconsistent faces), and passes **only the pruned context `C.map eqc`** (rather than `C.map eqc ++ Φ`) into recursive checks—cutting 5D cube-split runtime by `17.9×` while keeping soundness a one-line `.weaken`.
- **The comparison is memoized ([design](conversion-table.md), [ADR-44](../decisions/adr-44-conversion-table.md)):** `convTyWith`, `convTmWith` and `convNeutWith` are the specification. The program runs `convTy` and `convTm`. They apply the same rules (`convTyStep`, `convTmStep`, `convNeutStep`), and look each question up first, without the variables that it does not use. What the specification decides, they decide in the same way with the same fuel (`convTyWith_le_convTy`, `convTmWith_le_convTm`). What they decide, the specification decides in the same way with enough fuel (`convTy_ev_convTyWith`, `convTm_ev_convTmWith`). No rule may depend on a variable that the terms don't use, or on a variable's number (`conv_tren`).
- **Callback-factored conversion helpers:** Non-recursive comparison steps (`convNeutStep`, head/eliminator matchers) are factored out of `mutual` via callbacks to keep Lean elaboration fast and avoid `maxHeartbeats` spikes.
- **Explicit caller fuel budget:** The default `--fuel 1024` ([why](#the-default-fuel-595), configurable via `--fuel N`) runs in a single pass with zero fuel-search overhead, returning `.outOfFuel` honestly on exhaustion (`whnfTm_sound`, `convTy_sound`, `convTm_sound` hold for *every* `fuel : Nat`).
- **Fuel bounds depth, not work (defect `D10`, 2026-11-26 review).** The same fuel is passed to every recursive call, so it limits the depth of the call tree and guarantees termination with a distinct outcome. It does not limit the size of the tree. The depth that counts is that of the comparison with its table: an answer that was kept at a place with more fuel left is used at one with less. So a comparison can succeed with less fuel than `convTyWith` needs, and never needs more. A recursion that calls itself twice, on two different arguments, takes time that doubles with each step, as in any evaluator: `blow (succ k) b := andb (blow k true) (blow k b)`. Until 2026-12-31, two uses of one recursive result doubled the time too: `blow n` with `andb (blow k) (blow k)` took `8.7 s` for `n = 22` on the review host. The evaluator now computes such a result once ([ADR-36](../decisions/adr-36-shared-evaluation.md)). For what is left, the CLI offers `--timeout-ms N` (unverified driver code in `Main.lean`; exit `3`, `TIMEOUT`). A step counter threaded through `whnf` and `conv` would give a deterministic bound; [step-budget.md](step-budget.md) recommends not threading one now, and [ADR-22](../decisions.md#adr-22-cost-proofs-on-a-single-monadic-source) proves step counts per function instead. Numeric literals (`M10.0n`, below) remove the unary-numeral case of this cost; the general step counter stays open.
- **A raised `--fuel` can allow more depth than the stack holds (#640).** Lean then aborts the process, and nothing inside it can report that. So `check`, `check-module`, `elaborate` and `extract` run in a process of their own when `--fuel` is above its default, and if it ends because its stack is full, that is reported as `STACK_LIMIT` with exit `3` (`withStackLimit` in `Main.lean`, unverified). Any other abort is shown in the words of the system. That process also has a thread that ends it with its parent. When a limit on memory such as `ulimit -v 4000000` leaves no room for the thread, the command runs without it. At the default fuel no program is known that fills the stack by this route. `feijoa lsp` has no such process, so there a raised `--fuel` can still end the server.
- **Numeric literals and the literal evaluator (`M10.0n`, [numerals.md](numerals.md)).** `natLit k` is a weak-head value. `natRec` on a literal takes one lazy step, and `fhcom` at `Nat` reads a literal cap or tube as `zero` or `succ (natLit (k − 1))` (`natCanon`), except that under an empty face it returns a literal cap whole. When a literal occurs along the application spine of either side of a comparison at `Nat` (`hasLitArg`), `convNatLit` evaluates both sides as given with `evalNatLit` (`Feijoa/Kernel/Eval/Lit.lean`). The evaluator unfolds constants and β-reduces applications itself, so a definition's `natRec` with motive `Nat` reaches it rather than being unrolled by `whnfTm`. It computes that `natRec` over a literal by iteration, substituting numerals for recursive calls, so its depth is the nesting of definitions, and it spends one unit of a step budget (`litBudget fuel = fuel × 1024`, for the conversion fuel left at that comparison) per iteration. A step `succ^c ih` has the closed form `z + c · n` and a step that ignores its recursive result is evaluated once, so `add` needs no iteration. Products, powers, and truncated differences and quotients of arithmetic arguments also have closed forms, recognized by the shape of their definitions, and nothing that the definitions compute is lost ([#594](numerals.md#arithmetic-recognized-by-its-definition-594)). Equal values give `true`, different values `false`, a side without a value falls back to the lazy path, and running out of fuel or budget is `.outOfFuel` (never a fallback, which would break `convTm_mono`). `evalNatLit_sound` and `evalNatLit_mono` are pinned, and so are completeness theorems for the `LitEval` fragment (`litAll_complete`, `evalNatLit_complete`, `convNatLit_complete`, `convTmDirectCore_nat_lit_complete`; #14, PR #47). A term without a literal never reaches the evaluator, so files without literals are checked exactly as before.

### The default fuel (#595)

The default is `Kernel.defaultFuel`, 1,024, stated in this one place. The elaborator, the kernel, the extractor and the language server all use it. An evaluation that goes through a number step by step needs up to two levels of fuel for each unit, so `leq 5000 6000` stops with `OUT_OF_FUEL`, although with `--fuel 16384` it takes 0.05 s. A default of 16,384 was tried on 2026-12-31 and rejected, for how long a hopeless run then lasts.

- **No answer depends on it.** A check with more fuel gives the same answer, or gives one where it gave none (`checkSig_mono`). There is no such theorem for the elaborator, whose result the kernel checks.
- **What a hopeless run costs.** When `sub` counts down a number that the literal evaluator can't find, such as `fact 1200`, each step computes the head of the rest of that number again, down the whole recursion, because the evaluator does not share results. So `sub (slow n) (slow n) = 0`, for a factorial `slow` that has to be unrolled, takes a time that grows with `n` and with the fuel, and `n` can grow with the fuel:

  | `--fuel` | Comparisons up to about | `sub (slow n) (slow n) = 0` refused after (`n`) |
  | --- | --- | --- |
  | 1,024 | 500 | 0.4 s (51), 0.7 s (128) |
  | 2,048 | 1,000 | 1.2 s (102), 2.8 s (256) |
  | 4,096 | 2,000 | 4.7 s (204), 13.4 s (512) |
  | 16,384 | 8,100 | 96 s (`fact 1200` in place of `slow n`, which takes 0.06 s at 1,024) |

  Four times the fuel takes up to 18 times as long. The elaborator has its own evaluator, with the same weakness: `leq (fact 16) (fact 16)` by `tt` takes 1.1 s at 256 and 4.5 s at 1,024.
- **When to raise it.** Once the checker computes a shared number only once ([#623](https://github.com/d2b4/feijoa/issues/623), ADR-36), the time of a hopeless run should grow in proportion to the fuel, and a default of 16,384 can be measured again.
- **What others do.** Lean stops at a depth of 512 (`maxRecDepth`) in its elaborator, and its kernel has no such limit but the stack. Rocq's and Agda's conversion have none either, so a hopeless comparison runs until the user stops it. All three share results, so they don't pay for a number again at each step.
- **Until then.** A larger comparison needs more `--fuel`. For an inequality of any size `leq_of_sub_zero` takes one step. A closed form for a match on a comparison would need a new way for `checkDecl` ([#595](https://github.com/d2b4/feijoa/issues/595)).

### `F3` (`U l`, `El`, `lift`, `Glue`), `F4` (`List A`, `S¹`, `L5`) & `F5` (`Trunc A`) — verified
- **`F3` type-head normalization (`whnfTy`, verified):** Exposes `Ty` heads by normalizing `El a` via `whnfTm` on `a` (decoding `El (cBool l) ↦ Bool`, `El (cPi a b) ↦ Pi (El a) (El b)`, `El (cGlue φ t e b) ↦ Glue φ (El t) e (El b)`, `El (lift a) ↦ El a`, `El (cU l j) ↦ U j`), and reducing `Glue φ T e B ↦ T` whenever `entailsDec d Φ φ = true`.
- **`F3` term reduction & conversion (`whnfTm`, `convTy`, `convTm`, verified):** Adds `lift` commutation on codes, `cGlue`/`glueTm` face reductions under `Φ ⊢ φ`, `unglue` face & β-reduction ([when it computes](#when-unglue-computes-on-glue)), `com` in `Glue` (`comGlueReduct`, §2.11, with a tube that no face reaches replaced by `abort` first, [`liveTube`](../../Feijoa/Kernel/Eval/Base.lean)), `com` in `U l` (`comUReduct`, §2.12), `Glue` typed η, `U l` level equality, and stuck `El a ≡ El a'` fallback.
- **`F4` extensions (`M4.1`, `M4.3`, verified):**
  - **`List A`:** `whnfTy` decodes `El (cList a) ↦ List (El a)`; `whnfTm` adds `listRec` β (`nil`/`cons`), `lift_cList`, `com_list_{nil,cons}`, and `fhcom_{nil,cons}`; `bidir` checks `nil`/`cons` against `List A`, synthesizes `cList` (`U l`) and `listRec`.
  - **Circle `S¹`:** `whnfTy` decodes `El (cS1 l) ↦ S1`; `whnfTm` adds `loop 0/1 ↦ base`, `s1Rec` on `base`/`loop r`/`fhcom .s1`, `lift_cS1`, and `com_s1 ↦ fhcom .s1`; `bidir` synthesizes `base`, `loop r`, `cS1 l`, and `s1Rec` (checking `l⟨0/i⟩ ≡ b` and `l⟨1/i⟩ ≡ b`).
- **`F5` parameterized HITs (`M6.1`, `M6.3`, verified):**
  - **Propositional Truncation `Trunc A`:** `Ty.hasFhcom` (`true` for `.trunc` plus discrete heads) is separated from `Ty.isDiscreteHead` (`false` for `.trunc`, preventing `com_fhcom` collisions). `whnfTy` decodes `El (cTrunc a)`; `whnfTm` reduces `squash` endpoints, `truncRec` on constructors and `fhcom`, `coeTrunc` structurally, and unconditional `com_trunc`; `bidir` checks `inTrunc`/`squash` and synthesizes `cTrunc`/`truncRec`/`coeTrunc` (with `PathP`-encoded `truncSqTy`, zero `tsubst4`).
- **`F5b` declaration-level universe polymorphism (`M6.7`, verified):**
  - **Level algebra (`Feijoa/Syntax/Lvl.lean`):** Replaces concrete `Nat` universe indices with `Lvl` (`zero | succ l | lmax l₁ l₂ | lvar i`) without adding a 3rd AST index (`Ty d n`, `Tm d n` stay unchanged, `0` casts). Normal-form deciders `Lvl.leDec`, `Lvl.eqDec`, and `Lvl.ltDec` are proved sound and complete across all valuations `ρ : Nat → Nat` (`leDec_iff`, `eqDec_iff`, `ltDec_iff` pinned in `Audit.lean`, `[propext, Quot.sound]`).
  - **Polymorphic declarations & heterogeneous codes (`Feijoa/Rules/Stability/LSubst.lean`, `Kernel/`):** `Decl` carries `levelParams : Nat` and `Tm.const c ls` instantiates declaration `c` with `ls : List Lvl` (`ls.length = decl.levelParams`, checked by `checkDecl` / `bidir` with `.levelArityMismatch` and `.unboundLevelVar`). `cSum`, `cPi`, and `cSigma` are heterogeneous at `U (.lmax l₁ l₂)` (enabling cross-level `Equiv.{u, v}` and library `Lift.{u, v}` without duplicating `lift_c*` rules), and `convTy` compares `U l₁ ≡ U l₂` via `Lvl.eqDec`.
- **`F5c` Swan's identity type `Id` (`M6.12`, verified):**
  - `Ty.id A a₀ a₁` (`hasFhcom = true`, `isDiscreteHead = false`) and `Tm.{idIn,idRec,coeId,cId}` (`Tm.reflId a := .idIn .ctop (.plam a.dshift)`). `whnfTy` decodes `El (cId a a₀ a₁) ↦ Id (El a) a₀ a₁`; `whnfTm` reduces `idRec` on `idIn` via Swan's connection-free `idRecIdInReduct` (triggering `com_face` directly to `dTerm` when `Φ ⊢ φ`, giving strict judgmental `J` β on all motives) and on `fhcom .id`, `coeId` on `r = r'` / `idIn` / `fhcom .id`, `lift_cId`, and unconditional `com_id`; `bidir` checks `idIn φ p` (with pointwise constancy `p↑ @ i ≡ a₀↑` under `φ↑`, returning `.badIdConstant` on failure) and synthesizes `cId`, `idRec`, and `coeId` (returning `.notId` on non-`Id` targets).
- **Phase 7a `Conv.lean` speedup (`740ef43`):** Zero-fuel `stripLazyHead` (stripping `.ann`, reflexive `com`/`fhcom`, 1-step head β), head-first `sameFastHead` neutral comparison, and higher-`DeclId` 1-step δ-unfolding (`unfoldConstHeadOnce`) dropped `examples/surface/LoopSpace.fj` (`Ω¹(S¹) ≃ ℤ`) from `1,216 ms` to `~140 ms` (`8.72×`) with zero edits to `Eval.lean` or `Complete.lean`.
- **Layer `L5` — Fuel Monotonicity & Annotated Bidirectional Completeness (`M4.5`, extended through `F5c`):**
  - **Fuel monotonicity (`Feijoa/Kernel/Complete.lean`):** Proved via `OutcomeLe` that decided `.ok` and `.error` outcomes of `whnfTy`, `whnfTm`, `convTy`, `convTm`, `checkTyWf`, `bidir`, `checkDecl`, and `checkSig` are preserved for every `fuel' ≥ fuel`.
  - **Annotated bidirectional completeness:** Defined inductive `BidirTyWf`, `BidirSynth`, `BidirCheck`, `BidirDecl`, `BidirSig` parameterized by algorithmic conversion (`ConvTyOk`/`ConvTmOk := ∃ f, conv* f ... = .ok true`). A `BidirDecl` derivation may use any [way of comparing `glue` annotations](#when-unglue-computes-on-glue). Proved both **soundness** (`BidirSig_sound`) and **completeness / fuel sufficiency** (`checkDecl_complete`, `checkSig_complete`), proved direct conversion-free canonical β-normal completeness (`canonSig_complete`, including `CanonCheck.{idInBot,idInConst}` via `convTm_cbot` and `convTmWith_papp_plam_const`), and proved the formal unannotated β-redex counterexample (`unannotated_beta_redex_hasType` + `unannotated_beta_redex_uncheckable`). The general implication `TmEq → ConvTmOk` lies outside `L5`. For related work on normalization, see [Sterling and Angiuli](../bibliography.md#sterling-and-angiuli-2021).

### When `unglue` computes on `glue`

The β-rule says that `unglue φ e B (glueTm φ T e B t a)` is `a`, with the same `φ`, `e` and `B` in both. A well-typed program can hold an `unglue` and a `glueTm` whose annotations are equal but written differently, because conversion changes the type between them. While the evaluator compared the annotations as written, such an `unglue` was stuck, and a closed `Bool` could be neither `true` nor `false` ([#544](https://github.com/d2b4/feijoa/issues/544)). The kernel can now compare them after evaluation (`sameGlueWith`), and `sameGlueWith_beta` proves that the `unglue` then equals `a`:

- **Faces** are compared as formulas, with `cofEqDec`.
- **Base types** are normalized, including the types inside them (`normTyWith`), and then compared as written. A term inside a type, such as the end of a path type, is normalized only at its head.
- **Equivalences** are compared on each disjunct of the face: they agree if the disjunct cannot hold, or if both have the same weak-head normal form there. A term without free dimension variables has only faces that hold or cannot hold, and one that holds is reduced by the face rule first. So its equivalences are never what stops it.

Conversion of two stuck `unglue` terms compares the faces and the equivalences in the same way, and the base types with `convTy`.

**Four ways, one after the other.** `checkDecl` first checks a declaration with the annotations compared as written, and only if that fails, a second time with the comparison above. If that fails too, a third way also [reads levels from bodies](#the-level-of-an-application-588), and a fourth also [tries the sides of compositions on more faces](#the-faces-of-a-side-517). All four are one program with a parameter, `GlueCmp`, and the theorems hold for each. `checkDecl_of_with` proves that `checkDecl` accepts what any of them accepts, with the same fuel. A declaration that checked before #544 still checks, because the first way is the old checker: [a script](../research-log/2026-12-29-old-statements.md) has Lean prove it. With the second way alone nobody could show that. It evaluates annotations that the old checker left alone, so it would have to be proved that evaluating a well-typed term always ends, and no theorem here says so.

If no way accepts, `checkDecl` answers as follows:

- *All find an error:* it reports the error of the last way.
- *One or more run out of fuel:* it reports that it ran out of fuel. With more fuel that way might still accept, and more fuel must never change an answer (`checkDecl_mono`).

**Costs.**
- *A declaration that the first way accepts* costs what it did before. `feijoa check --json --stats --root lib lib/Lib.fj` makes 1,832,275,613 allocations with and without this change (measured 2026-12-29).
- *A declaration that the first way refuses* is checked up to four times, so an error takes up to about four times as long to appear, and more if the later ways evaluate much. The declarations before it are not checked again.
- *The second way* normalizes both base types, and evaluates both equivalences on each disjunct of the face that can hold. It does so only where the annotations differ as written.
- *The third way* evaluates a type under a binder where the second says that two types differ.
- *The fourth way* evaluates the side of a stuck composition once more on each face that may help.
- *The proofs* carry the parameter as an instance argument, so that most of them do not mention it.

The extractor uses the same evaluator, always with the comparison above.

**Why compare at all.** The checker has already found that the two `Glue` types are equal. But the rules do not say that equal `Glue` types have equal parts, and without that the β-rule does not apply. The rules cannot say it for every face: where `φ` holds, `Glue φ T e B` is `T`, which says nothing about `B` or `e`. The two equivalences may also have different types as far as the checker knows, because `unglue` does not record `T`. The proof therefore asks for one term that equals each of them at its own type (`Joinable`, in [GlueAnnotations.lean](../../Feijoa/Rules/Inversion/GlueAnnotations.lean)).

**What is still refused.** Some equal annotations are not recognized, and then a derivable equation is refused. Three kinds are known:

- On a face that can hold, equivalences that differ below the head, such as `idEquiv Bool` and `((fun x => x), snd (idEquiv Bool))`.
- Base types with a term inside that differs below the head, such as `Path Nat (succ (ident 0)) 1` and `Path Nat 1 1`, where `ident` returns its argument. This can still leave a closed term stuck.
- Universe levels that are equal but written differently.

**Alternatives.**
- *Compute without comparing.* [Agda](../bibliography.md#agda-glue-primitives) does this: its `unglue` returns the base of any `glue` term and ignores the annotations. It would remove the limits above, but here no rule justifies the step, so `whnfTm_sound` could not be proved.
- *Add a rule that equal `Glue` types have equal parts when the face cannot hold.* That would also settle the closed terms that are still stuck. But it changes the rules, the model would have to be shown to satisfy it, and none of the examples in the issue needs it.
- *Compare with full conversion.* That would also remove most of the limits. Conversion calls the evaluator, so the two would have to be defined and proved together, which would rewrite most of their proofs.
- *Compare only after evaluation.* The checker would be simpler and never check anything twice. But the completeness theorems (`checkDecl_complete`, `checkSig_complete`) would then speak of other derivations than before, and nothing would show that the old ones are among them (see "Four ways").
- *Leave it as a documented limit.* Then a closed `Bool` might not compute, and computing such a term is what the kernel is for.

What would change this choice: a program from the library that one of the remaining limits refuses. The 132 modules of `lib/` do not even need the second way: `main` at `06c9549`, which only compares annotations as written, accepts them all (checked 2026-12-29). A proof that evaluation ends on well-typed terms would make the first way unnecessary.

### The level of an application (#588)

To compare the codes of two function types, sigma types or quotients, conversion needs the universe level of each part (`inferCodeLvl`). A part can be an application that has not been computed, as `(fun y => A -> B) x` is after a lemma about every family `P` is used at `fun y => A -> B`. Conversion computes the application and reads the level of the result. But if the result is again a function type, a sigma type or a quotient, or has one inside, `inferCodeLvlExact` gives no level. For those the level of the whole is the larger of the levels of two parts, one of which stands under a binder, and the soundness proof would have to carry an equation between levels out of that binder, which no theorem here does.

`inferBodyLvl` reads the level in another place: from the body of the function, under its binders and before the argument is put in. A level does not depend on the argument, and `inferBodyLvl_sound` proves that the application then has a type of that level.

**This runs only in the last two of the four ways of `checkDecl`** ([above](#when-unglue-computes-on-glue)). It would be simpler to do it always, and more declarations would be accepted at the first attempt. But looking for a level can run out of fuel, and then the whole comparison does, where without a level it would have gone on to unfold a constant and accepted. Two such declarations are in `FeijoaTests/Core.lean`. Treating the lack of fuel as "no level" is no way out, because more fuel could then change an answer from "different" to "equal" (`convTm_mono`).

### The faces of a side (#517)

Going once round the circle and back is `inl 1` in `Sum Nat Nat`. As a composition along `helix` whose tube has a face that can hold, it was refused as an unequal end of a path. Such a composition runs through nested compositions, and two things stopped the evaluator, although the cap and the side computed to `inl` on every face:

- **`faceUnsticks` answered no where it could not tell.** It walks along a stuck term and asks whether a face decides something there. The caps and sides of nested compositions are not in normal form, so the walk ends at redexes such as a projection from a pair. The fourth way answers yes there if an eliminator is applied to them. A wrong yes costs time, and a wrong no leaves the composition stuck. The time can double with each level: 16 compositions, each the side of the next and all stuck around a redex, take 16 ms in the first way and 73 s in the fourth (interpreted). A source file hardly shows it, because each level needs a dimension of its own, and checking those takes `2^n` steps in every way.
- **A face can be a disjunction under a `∀`.** The rule for `Glue` makes faces such as `∀ j. (i = 0 ∨ i = 1)`, and only a disjunction at the top was taken apart. The fourth way writes this one as `(∀ j. i = 0) ∨ (∀ j. i = 1)` first (`cofCases`). `cofNf_cofCases` proves that the two have the same normal form, so they hold on the same faces.

**This runs only in the last way of `checkDecl`,** for the reason given [above](#the-level-of-an-application-588): evaluating a side on one more face can run out of fuel where the other ways went on without it. So nothing that was accepted before is refused, and `checkDecl_of_with` proves it.

**The cost still grows quickly:** one loop takes 0.2 s, two take 1.5 s, three take 15 s and 480 MB, and four take 5 minutes and 5.8 GB. So the factor itself grows, from 6 to 11 to 19, and on a machine with less memory the check of four loops ends in a panic, where it was refused after 14 s before. Each level evaluates its cap and its side on each face anew, and no result is shared between two faces. Two ways to change that:

- *A side that holds one value for each face,* as the systems of [Cubical Agda](../bibliography.md#agda-glue-primitives) do, in place of one term that is evaluated on each.
- *Values shared between faces.* The evaluator that shares ([ADR-36](../decisions/adr-36-shared-evaluation.md)) keeps what it found under one face, and starts anew under another.

Neither is tried. No file in `lib/` needs one: it is accepted by the first three ways.

## Bidirectional typechecking

The executable checker splits into:
- `inferType (fuel) (S) (Ψ) (Φ) (Γ) (t) : CheckOutcome Ty` — variables, constants, `true`/`false`/`zero`/`tt`, domain-annotated `lam (x : A) t` (when `t` synthesizes), applications, `fst`/`snd`, `papp`, eliminators (which carry motives), `com`, `fhcom`, explicit type annotations `ann t A`, and **`F3` synthesizing forms**:
  - Every universe code synthesizes its exact `U l`: base codes `cEmpty l`/`cUnit l`/`cBool l`/`cNat l`/`cS1 l` synthesize `U l`; `cU l j` verifies `Lvl.Lt j l` (else `.error .invalidUniverseLevel`) and synthesizes `U l`; `cSum`/`cPi`/`cSigma` infer subcode levels `l₁`, `l₂` and synthesize `U (.lmax l₁ l₂)`; `cPathP`/`cGlue` infer subcode levels and require level equivalence via `Lvl.eqDec` (returning `.error .levelMismatch` on mismatch); `cList`/`cTrunc`/`cId` synthesize the operand code's `U l`; `lift a` infers `U l` from `a` and synthesizes `U (.succ l)`.
  - `unglue φ e g` infers `Glue φ' T e' B` from `g` (after `whnfTy`), checks face/equivalence agreement, and synthesizes `B`.
- `checkType (fuel) (S) (Ψ) (Φ) (Γ) (t) (A) : CheckOutcome Unit` — `lam (x : A) t` (checking domain conversion and body against expected `Π`), `pair`, `inl`/`inr`, `plam`, `abort`, `split`, and **`F3` `glue φ t a`** check against an expected type (after exposing the expected type's head via `whnfTy`).
  - For `plam (i . t)` against `PathP (i . A) a₀ a₁`: check `t` against `A` in `(Ψ + 1, Φ↑, Γ↑)`, then run typed conversion checking `t⟨0/i⟩ ≡ a₀ : A⟨0/i⟩` and `t⟨1/i⟩ ≡ a₁ : A⟨1/i⟩`.
  - For `com` and `split`: check pairwise overlap compatibility under combined faces (`Φ, φ, ψ`) and cap compatibility under `(Φ, φ)` at `r`.
  - For `glue φ t a` against `Glue φ' T e B`: check `cofEqDec d Φ φ φ'`, check `t : T` under `(Φ, φ)`, check `a : B` under `Φ`, and check boundary `app (fst e) t ≡ a : B` under `(Φ, φ)` (returning `.error .badGlueBoundary` on mismatch).
  - Fallthrough from `checkType` to `inferType` calls `convTy` on the synthesized and expected types.
- `checkDecl (fuel) (S) (D) : CheckOutcome Unit` — checks well-formedness of `D.type` in empty `(·, ·, ·)`, checks `D.body` (unless `assumption`), and validates appending `D` to `S`. If this fails, it tries once more with [another comparison of `glue` annotations](#when-unglue-computes-on-glue).

- **Bidirectional annotation discipline (important for L5 completeness):** Checking-only introductions (`pair`, `inl`, `inr`, `plam`, `split`, `abort`, `glue`) do **not** synthesize types in `inferType`. Consequently, an unannotated β-redex such as `fst (pair zero zero)` is declaratively derivable (`HasType`) yet rejected by `checkDecl` with `.error .cannotInfer` for *every* `fuel : Nat`; adding an explicit annotation (`fst ((zero, zero) : Sigma (x : Nat) * Nat)`) checks immediately. Any L5 completeness theorem must therefore quantify over a formally specified **bidirectional well-annotated fragment** (or pair declarative derivations with an annotation-inserting elaboration theorem).

## Soundness-first proof strategy

A major architectural advantage of Feijoa's standalone verified kernel is separating **soundness** from **completeness/normalization**:

| Layer | Proof obligation | Required for `feijoa check` soundness? | Current status (`F1`–`F6b` complete) |
| --- | --- | --- | --- |
| **L1. Entailment soundness & completeness** | `entailsDec d Φ φ = true ↔ CofEntails Φ φ` | **Yes** (`F2+`) | **Verified** (`Feijoa/Kernel/Cof.lean`, pinned in `Audit.lean`) |
| **L2. Evaluator preservation** | `whnfTm = .ok t' → TmEq ... t t' T ∧ HasType ... t' T` | **Yes** (from `F1`) | **Verified (`F1`–`F6b`)** (`whnfTy_sound`, `whnfTm_sound`, pinned in `Audit.lean`) |
| **L3. Conversion soundness** | `convTy = .ok true → TyEq` and `convTm = .ok true → TmEq` | **Yes** (from `F1`) | **Verified (`F1`–`F6b`)** (`convTy_sound`, `convTm_sound`, pinned in `Audit.lean`) |
| **L4. Checker soundness** | `checkDecl = .ok () → SigWf (S.snoc d)` and `checkSig = .ok () → SigWf S` | **Yes** (from `F1`) | **Verified (`F1`–`F6b`)** (`checkTyWf_sound`, `inferType_sound`, `checkType_sound`, `checkDecl_sound`, `checkSig_sound` pinned & audited in `Audit.lean`) |
| **L5. Fuel monotonicity & annotated bidirectional completeness** | Fuel monotonicity for all kernel algorithms + every `BidirDecl`/`BidirSig` derivation succeeds at some `fuel` (with conversion-free `CanonSig` completeness) | **No** (quality guarantee) | **Verified (`F1`–`F6b`, `M4.5`–`M6.12`)** (`Feijoa/Kernel/Complete.lean`: `whnf*_mono`, `conv*_mono`, `checkSig_mono`, `checkDecl_complete`, `checkSig_complete`, `BidirSig_sound`, `canonSig_complete`, and formal `unannotated_beta_redex_uncheckable` counterexample, plus the `codeRed` and literal-evaluator completeness theorems, all pinned in `Audit.lean` strictly within `[propext, Quot.sound]`) |

This layering delivered **complete, `[propext, Quot.sound]` soundness and Layer `L5` completeness theorems** across all of `F1`–`F6b` without blocking on full open cubical gluing normalization.
