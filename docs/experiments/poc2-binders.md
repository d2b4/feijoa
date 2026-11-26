# PoC 2 Report: Dual-Scope Binder Representation Shootout

- **Date:** 2026-11-21
- **Artifacts:** `Feijoa/Experiments/BindersScoped.lean` (Variant A) and `Feijoa/Experiments/BindersUnscoped.lean` (Variant B) *(retired to git history after graduation)*
- **Replay:** retained in Git history. `Feijoa/Experiments/Binders{Scoped,Unscoped}.lean` is in the tree at `50a425c` (the parent of the retirement commit `901d640`); build it there with `lake build FeijoaExperiments`.
- **Gated decision:** [ADR-06](../decisions.md#adr-06-binder-representation-in-core-syntax)
- **Status:** Concluded (provisional preference selected with clear trade-off caveats)

## Findings and recommendation

1. **Both variants proved the full dual-scope substitution algebra (including `(t[γ])⟨σ⟩ = (t⟨σ⟩)[γ⟨σ⟩]` and bidirectional `check_sound`) with zero dependent casts (`0` uses of `▸`/`cast`) and `[propext, Quot.sound]` axioms only.**
2. **Variant A (well-scoped `Fin d`, `Fin n`) was slightly shorter and eliminated all scoping side-conditions (`572` total / `502` code lines vs. `595` total / `525` code lines; `0` `.scoped` checks vs. `15`).** Surprisingly, even with *dual* indices `(d n : Nat)`, Lean 4.36.0's `deriving DecidableEq` worked out of the box on mutually inductive indexed `Ty d n` / `Tm d n`, and no `cast` was needed because every binder incremented `d` or `n` by `+ 1` (`Fin (d + 1)`, `Fin (n + 1)`) via explicit renaming/substitution maps rather than arithmetic shifts `n + k`.
3. **Variant B (unscoped `Nat` + `scoped` predicates) compiled 2.1× faster (`1.46 s` vs. `3.05 s`).** Dependent `DecidableEq` elaboration on indexed mutual inductives (`Ty d n`, `Tm d n`) added ~1.5 s even on this 8-constructor fragment.
4. **Two reusable Lean 4 engineering discoveries (independent of binder choice):**
   - **Mandatory lemma ordering for dual-scope cubical syntax:** `TSub.liftDim_comp` depends on `Tm.tsubst_dsubst_comm`, so **`tsubst_dsubst_comm` must be proved before `tsubst_comp`**.
   - **Lean 4.36.0 well-founded measure axiom trap:** Writing `termination_by 2 * sizeOf t` / `2 * sizeOf t + 1` on mutual `inferType`/`checkType` silently pulled `Classical.choice` into `check_sound` via Lean's arithmetic `decreasing_tactic` fallback. Switching to a lexicographic pair `termination_by (sizeOf t, 0)` / `(sizeOf t, 1)` eliminated `Classical.choice` completely (`[propext, Quot.sound]` only). (And PoC 3 later showed a single structural `bidir` function avoids `termination_by` entirely!)

**Working preference (revisable):** **Prefer Variant A (well-scoped `Fin d`, `Fin n`) for `F1` core syntax** — *with an explicit exit ramp to Variant B* if `F2` cofibration/telescope operations (`d + k` shifts or NbE semantic closures) introduce dependent-index cast friction or slow elaboration beyond ~3× unscoped build times.

## Side-by-side measurements

| Metric | Variant A: Well-scoped (`Fin d`, `Fin n`) | Variant B: Unscoped (`Nat` + `scoped`) |
| --- | --- | --- |
| Total lines | 572 | 595 |
| Non-blank / non-comment code lines | 502 | 525 |
| Explicit casts / transports (`▸`, `cast`, `HEq`) | **0** | **0** |
| Explicit `.scoped` predicates / checks | **0** | 15 |
| Context lookup return type | Total (`Ty d n`) | Partial (`Option Ty`) |
| `deriving DecidableEq` on mutual `Ty`/`Tm` | Works out of the box | Works out of the box |
| Clean compile time (`lake env lean`) | `3.05 s` real | `1.46 s` real |
| `#print axioms` (`tsubst_dsubst_comm`, `tsubst_comp`, `check_sound`) | `[propext, Quot.sound]` | `[propext, Quot.sound]` |
| Warnings / `sorry` | 0 / 0 | 0 / 0 |

## Subtle risks not yet stressed by PoC 2

A fair scientific evaluation must note what PoC 2 did **not** yet test:
- **Multi-binder telescopes (`Γ ++ Δ`) and weakening by `k` variables (`n + k`):** Well-scoped `Fin` avoids casts only as long as every shift is a renaming function `Fin n → Fin m` rather than index arithmetic `n + (k + 1) = (n + k) + 1`. If `F2` telescopes or `Glue` systems naturally require arithmetic index identities, Variant A will start paying cast overhead that Variant B avoids.
- **Scale of `deriving DecidableEq` compile time:** At 8 constructors, Variant A was already 2.1× slower to elaborate (`3.05 s` vs `1.46 s`). At `F2`/`F3` (~25–35 constructors including `Cof`, `com`, `Glue`, `U`), `deriving DecidableEq` on mutually indexed inductives should be timed carefully (or replaced with a hand-written `BEq`/`LawfulBEq` if `deriving` slows down).
- **Elaboration boundary:** Notice PoC 3 used unscoped de Bruijn locals (`Nat`) for quick prototyping with named globals, while well-scoped `Fin` makes the resolver produce a statically scoped `Tm d n` directly—meaning the kernel never needs `.scoped` checks at all. That is a strong point in Variant A's favor if compile time stays fast.
