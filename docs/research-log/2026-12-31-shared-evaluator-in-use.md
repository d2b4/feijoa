# 2026-12-31 — The Checker and the Extractor Compute Each Argument Once (#623)

- **Question:** Can the checker and the extractor run the evaluator of [ADR-36](../decisions/adr-36-shared-evaluation.md) and keep every theorem, and what does that gain and cost? The evaluator and its proofs came [before](2026-12-31-shared-evaluator-proofs.md).
- **Change:** the literal evaluator, the comparison, the checker and the extractor call `headTm` and `headTy` ([`Eval/Head.lean`](../../Feijoa/Kernel/Eval/Head.lean)), which run `Kernel.Shared.whnfTm` and `whnfTy`. The class `GlueCmp`, which all of them carry already, has a third field, `head`. With `.terms` in it, they run `Kernel.whnfTm`, the evaluator that substitutes and that the proofs take as the specification. Every program uses `.shared`.
- **Proofs:** soundness and monotonicity of `headTm` follow from the theorems about the two evaluators. Completeness needs more, because the two evaluators do not answer with the same fuel. The new one finds values that were computed elsewhere, and where it does, the old one needs more fuel for the same answer. `OutcomeEv o g` says that `g F` gives the outcome `o` for every large enough fuel `F`, unless `o` ran out of fuel. `MoreFuel` describes two runs, of which the second has at least as much fuel, or the other evaluator and as much fuel as it needs. From this, one proof through the literal evaluator, the comparison and the checker gives both: more fuel changes no answer, and

  ```lean
  theorem checkDeclHead_ev (w₁ w₂ : HeadWay) (fuel : Nat) (S : Sig) (d : Decl) :
      OutcomeEv (checkDeclHead w₁ fuel S d) fun F => checkDeclHead w₂ F S d
  ```

  `checkDeclHead .shared` is `checkDecl`, by `rfl`. All of it rests on `propext` and `Quot.sound` only.
- **The pinned statements:** of the 486 before, 402 read the same and mention nothing that changed, and none is gone. 84 changed, and in 81 of these the text is the same but a function or relation behind it changed, such as `checkDecl` or `BidirDecl`. The other three, `evalNatLit_closed`, `convTm_closed` and `convTy_closed`, got one more argument, the evaluator to use, so they say more than before. [`old_statements.py`](../experiments/shared-evaluation/old_statements.py) copies the definitions from before the change and proves in Lean that the check of a declaration and the relations of the completeness theorems, `BidirDecl` and `BidirSig`, mean the same.
- **Cost bounds** ([ADR-40](../decisions/adr-40-prefer-proofs.md)): `Feijoa/Cost/Evaluator.lean` bounds the steps of finding the variables that a term reads, by the size of the term, and of reading the environment and the table of definitions. 17 functions of the evaluator are in the list of those without a bound. The evaluator itself runs the user's program and can't have one. The others are linear passes over an environment, a list or the table, and could.
- **Time and memory:** both programs built from `6eb899a`, before and after the switch. One run each on a 4-core cloud worker, with `--fuel 2000000`, the search with the default:

  | Program | Size | Before | After |
  | --- | ---: | ---: | ---: |
  | `twice`: recursive result used twice | 4,000 | over 20 s | 0.01 s, 27 MB |
  | `pair` | 4,000 | over 20 s | 0.02 s, 31 MB |
  | The library's search for a repeated value, imports included | 15 | 3.29 s, 1,351 MB | 1.77 s, 46 MB |
  | | 40 | over 20 s | 2.89 s, 80 MB |
  | `append` | 2,000 | 0.18 s, 19 MB | 1.25 s, 23 MB |
  | `loop` | 2,000 | 1.96 s, 19 MB | 6.12 s, 23 MB |
  | `reverse` | 2,000 | 1.39 s, 20 MB | 3.72 s, 53 MB |
  | `sort` | 2,000 | 1.15 s, 21 MB | 6.19 s, 82 MB |
  | `read twice` | 2,000 | 1.31 s, 19 MB | 6.04 s, 62 MB |

  So programs that use nothing twice take 3 to 7 times as long. ADR-36 accepted that. The last five rows are quadratic in both programs.

  **The library and the examples take the same time.** Checking `lib/` and then each file of `examples/`, with programs built from `0db714e` and from this change merged with it, took 285 s of processor time before and 283 s after, side by side. The 280 output files are the same, byte for byte, and so is the report.

  **The stack.** With `--fuel 100000000` and a stack of 8 MB, a recursion 500,000 deep checks and one 550,000 deep overflows. Before, 1,000,000 checks. At the default fuel nothing changes ([issue 640](https://github.com/d2b4/feijoa/issues/640)).
- **What keeps the gain:** in `tests/boundaries.sh`, allocation counts at 48, 96 and 192 for a result, an argument, a pair and an accumulator that are used twice, which must grow in step with the size, and at 8, 16 and 32 for the search. Another test holds the memory of a loop and three programs on lists of 1,000 elements below 120 MB. They take up to 73 MB, and faulty versions of the evaluator, which kept more arguments, took 178 to 399 MB.
- **Two lessons about Lean:**
  - Our tests check many programs by `rfl`, so Lean has to run the checker. Lean compiled the mutual recursion of the evaluator by well-founded recursion, which `rfl` can't unfold. `termination_by structural fuel` repaired that.
  - One function still got stuck, since it matched the fuel together with a computed value. Matching the fuel first, and then the value, repaired it.
- **Replay:** `bash scripts/verify.sh`. For the statements, `bash scripts/bazel.sh build //:FeijoaAudit`, then `python3 -I docs/experiments/shared-evaluation/old_statements.py BASE DIR LEAN`, where `BASE` is `0db714e`, the last commit before the switch. For the table, [`measure.py`](../experiments/shared-evaluation/measure.py) with `OLD=` and `NEW=` programs built from the commits before and after.
- **Not proved:** a bound on time or memory for a whole evaluation, and that an argument is computed only once, which the tests above check.
- **Chains of definitions.** In [#636](https://github.com/d2b4/feijoa/issues/636), each definition uses the one before twice. 22 of them took 3.19 s and take 0.00 s now, and 200 take 0.01 s. `tests/boundaries.sh` has this chain at 48, 96 and 192.
- **What got slower:** the two cases of #636 that still double with each level. 20 `let`s over numbers, compared with a literal, take 7.1 s in place of 4.7 s. A program with 20 `let`s around a type that depends on the last one takes 10.1 to 12.3 s to extract in place of 5.4 s, and up to 20.2 s in place of 10.7 s to refuse. The extractor also evaluates programs that use nothing twice: a search over all pairs of `Fin 100` takes 1.18 s in place of 0.69 s to extract, and one over `Fin 200` 8.3 s in place of 4.4 s (measured at `60b7086`). The search for a repeated value in `Fin 19`, which uses values twice, takes 2.0 s in place of 6.4 s.
- **The memory of a deep recursion:** 500,000 deep with `--fuel 100000000`, it takes 1,351 MB in place of 579 MB.
- **Left open:** numbers still copy ([#636](https://github.com/d2b4/feijoa/issues/636)), and composition and coercion do not share ([#517](https://github.com/d2b4/feijoa/issues/517)).
