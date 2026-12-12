# PoC 11 Report: `F6` Set Quotients (`Quot A R`) & Homotopy Pushouts (`Pushout A B C f g`)

- **Date:** 2026-11-25
- **Artifact:** Ephemeral standalone Lean `4.36.0` verification spike (`1,940` LOC compiled against mainline `Feijoa.Syntax.{Dim,Cof}`, `Feijoa.Kernel.Cof`, and `Feijoa.Model.Kan.Base` in `6.24 s`, strictly Mathlib-free, retired after recording results per [organization.md](../organization.md#proof-of-concept-poc-lifecycle))
- **Replay:** not retained. The spike was compiled outside the repository and never committed, so the counts and timings below are a project report that cannot be replayed (recorded by the 2026-11-26 review, defect `D11`). The results that matter are re-established by the mainline theorems the gated milestone pins, once `M10.1`–`M10.4` land.
- **Gated milestones / decisions:** Phase 10 (`F6` Core & `V2` Structures: `M10.0`–`M10.4`), [docs/design/rule-sheet.md](../design/rule-sheet.md#8-fragment-f6-set-quotients-quot-a-r-and-homotopy-pushouts-pushout-a-b-c-f-g)
- **Status:** **Concluded — clears `M10.0` gate cleanly.** All `12` constructive syntax, operational determinism, Cavallo–Harper boundary, and Kripke PER separation theorems compiled with **0 errors, 0 warnings, 0 dependent casts, and strictly `[propext, Quot.sound]`** (zero `Classical.choice`, zero `sorryAx`, zero Mathlib).

---

## Core risks targeted

Extending `F1`–`F5c` with Set Quotients (`Quot A R`) and Homotopy Pushouts (`Pushout A B C f g`) introduced five technical hazards not encountered in `Susp A`, `Trunc A`, or Swan's `Id`:

1. **`quotTrunc` 4-boundary determinism (`Step_det`) vs. restriction stability:**
   - The h-set constructor `quotTrunc x y p q r s : Quot A R` has four boundaries (`r = 0 ↦ p @ s`, `r = 1 ↦ q @ s`, `s = 0 ↦ x`, `s = 1 ↦ y`), which overlap at the four corners `(0, 0), (0, 1), (1, 0), (1, 1)` where `p @ 0` is only *semantically* (`QuotRel`) equal to `x` for open `p`.
2. **`quotRec` binder explosion:**
   - A naive `quotRec` carrying explicit binder branches for both `quotEq` (`a0, a1, rel, i`) and `quotTrunc` (`x, y, p, q, u, v, hp, hq, i, j`) would introduce `n + 8` AST binders and `tsubst8`.
3. **Untyped small-step `Step` reduction for `glueP`:**
   - `Feijoa/Model/Step.lean` is untyped (`Step : Sig → Tm d 0 → Tm d 0 → Prop`), so `glueP` at `r = 0` (`inlP (f c)`) and `r = 1` (`inrP (g c)`) needs access to the span maps `f` and `g` without consulting a typing derivation.
4. **Coercion across varying span maps (`coePushout` on `glueP`, [Cavallo–Harper](../bibliography.md#cavallo-and-harper-2019) POPL 2019 §3.2 and §4.2; the pushout case is worked in [Coquand, Huber and Mörtberg](../bibliography.md#coquand-huber-and-mörtberg-2018) §3.3.5):**
   - For varying `f(i) : C(i) → A(i)`, `f(r') (coe C r r' c)` is not judgmentally equal to `coe A r r' (f(r) c)`, so naive structural `coePushout` on `glueP` violates `s = 0` / `s = 1` boundary coherence.
5. **Constructive quotient effectiveness / separation & Pushout non-triviality in `[propext, Quot.sound]`:**
   - `QuotRel` must model a relation-indexed `RelPer d` AND prove genuine separation on a **non-trivial** equivalence relation (not just the empty relation), while `PushoutRel` must handle function-term span parameters `(f0, g0)` and separate both empty spans (`inlP ≠ inrP`) and circle-like spans (`Pushout Unit Unit Bool`).

---

## Findings and concrete design locks for `M10.1`–`M10.4`

### 1. Set Quotients `Quot A R` (`F6a` — `M10.1`–`M10.2`)

- **Core AST (`0` casts):**
  - `Ty.quot (A : Ty d n) (R : Ty d (n + 2))` (`x : A, y : A ⊢ R type`, matching `Ty.pi`/`Ty.sigma` binder style and avoiding universe-level lock-in on `R`), with `hasFhcom = true`, `isDiscreteHead = false`, `isF2Skeleton = false`.
  - `Tm.cQuot (a : Tm d n) (r : Tm d (n + 2))` at `U (.lmax l₁ l₂)` (automatically supporting heterogeneous `(A : U u, R : A → A → U v) ⇒ Quot A R : U (max u v)`).
  - `Tm.quotIn a`, `Tm.quotEq a0 a1 rel r`, `Tm.quotTrunc x y p q r s`, `Tm.quotRec C f eq tr x`, `Tm.coeQuot A R r r' b`.
- **Deterministic 4-boundary priority for `quotTrunc` in `Step`:**
  - `r = 0 ↦ p @ s` and `r = 1 ↦ q @ s` fire unconditionally; `s = 0 ↦ x` and `s = 1 ↦ y` require `r ≠ 0 ∧ r ≠ 1`.
  - Verified exact determinism (`mstep_det` in `[propext]`) AND all four corner coherences in `QuotRel.res` and `quotTrunc_ok` (`[propext, Quot.sound]`): at `(0, 0)`, `p @ 0` is `QuotRel`-equal to `x` via the path-endpoint hypothesis `hp0`.
- **Binder-minimal `quotRec` (reusing `truncSqTy` strategy):**
  - `f : Tm d (n + 1)` (bound `a : A`), while `eq : Tm d n` has closed `Π`/`PathP` type `quotEqTy A R C f` and `tr : Tm d n` has closed `Π`/`PathP` type `quotSetTy A R C` (`0` extra AST binders beyond `n + 1`, `0` `tsubst4`–`tsubst8`).
  - Library `V2.Quotient` proves `isSetToQuotSet` once in Feijoa itself (and for non-dependent sets `B`, `tr` is literally `fun _ _ _ _ u v hp hq => hSet u v hp hq`).
- **Filler-based `coeQuot` (zero regularity assumptions):**
  - `coeQuot A R r r' (quotIn a) ≡ quotIn (coe A r r' a)`.
  - `coeQuot A R r r' (quotEq a0 a1 rel s) ≡ quotEq a0' a1' rel' s`, transporting `rel` along `RLine(j) := R(j, coe A r j a0, coe A r j a1)` (`R.tsubst2 a0Line a1Line`, reusing `F5c`'s `TSub.pair2`).
  - `coeQuot A R t0 t1 (quotTrunc x y p q r s) ≡ quotTrunc x' y' p' q' r s` with `p' := <j> coeQuot A[wk1] R[wk1] t0↑ t1↑ (p @ j)` (exact match on all 5 boundaries `r=0, r=1, s=0, s=1, t0=t1`).
  - Unconditional `com_quot` via `fhcom (Quot ...)` + `coeQuot` (identical to `com_trunc`).
- **Model (`RelPer d`, `QuotRel`/`QuotExp`, constructive separation):**
  - `RelPer d` mirrors `FamPer d` for binary type families `R : Ty d (n + 2)`.
  - `ParityEval` handles both canonical `quotIn a` and canonical stuck 0-dim `fhcom (Quot A R)` (via its cap), proving `poc11_quot_parity_zero_ne_one` and `poc11_quot_parity_no_path` on the non-trivial mod-2 equivalence relation on `Nat`.

### 2. Homotopy Pushouts `Pushout A B C f g` (`F6b` — `M10.4`)

- **Core AST (`0` casts):**
  - `Ty.pushout (A B C : Ty d n) (f g : Tm d n)` (`f : C → A`, `g : C → B` — zero extra term binders!), `Tm.cPushout a b c f g` at `U (.lmax l₁ (.lmax l₂ l₃))`.
  - `Tm.inlP a`, `Tm.inrP b`, `Tm.glueP f g c r` (carrying `f, g` explicitly in `V1` core so untyped `Step` reduces `glueP f g c 0 ↦ inlP (app f c)` and `glueP f g c 1 ↦ inrP (app g c)` directly; `V2` elaborator fills `f, g` from expected `Pushout A B C f g` when authors write `glueP c r`), `Tm.pushoutRec C fl fr fg x` (matching `suspRec`'s `d + 1, n + 1` branch scope), `Tm.coePushout A B C f g r r' b`.
- **Cavallo–Harper 1-`fhcom` `coePushoutGlueReduct`:**
  - `coePushout A B C f g r r' (glueP _ _ c s)` reduces to a single `fhcom` from `r'` to `r` on boundary `s = 0 ∨ s = 1` with cap `glueP f⟨r'⟩ g⟨r'⟩ (coe C r r' c) s` and tube `split (s = 0) => inlP (coe A j r' (f(j) (coe C r j c))) | (s = 1) => inrP (coe B j r' (g(j) (coe C r j c)))`.
  - Verified all three exact boundary reductions (`coePushoutGlue_at_zero`, `coePushoutGlue_at_one`, `coePushoutGlue_at_refl`) matching `inlP`/`inrP`/`r = r'` judgmentally with zero regularity assumptions.
- **Model (`PushoutRel`/`PushoutExp`, following `IdPer` term-parameter pattern):**
  - `PushoutRel RA RB RC f0 g0` pins span maps via `ArrPer RC RA` / `ArrPer RC RB` (restriction-invariant and congruence-invariant in `(f0, g0)`), proving `PushoutRel.res`, `poc11_pushout_empty_inl_ne_inr` (`Pushout Unit Unit Empty`), and `poc11_pushout_s1_glue_winding_distinct` (`Pushout Unit Unit Bool` 1-cochain winding separation).

---

## Verified lemma & axiom inventory (`lake env lean`, `6.24 s`, `0` warnings)

| Lemma | Statement verified in spike | Axioms (`#print axioms`) |
| --- | --- | --- |
| `MTm.dsubst_comp` | Dual-scoped dimension substitution composition across `Quot` & `Pushout` (`0` casts) | `[propext, Quot.sound]` |
| `mstep_det` | Exact small-step determinism across all `Quot` (incl. 4-boundary `quotTrunc`) & `Pushout` rules | `[propext]` |
| `QuotRel.res` | Full restriction stability of mutual `QuotRel`/`QuotExp` across `quotIn`, `quotEq`, all 4 `quotTrunc` faces, `fhcom`, `coh_exp` | `[propext, Quot.sound]` |
| `quotTrunc_ok` | `quotTrunc` introduction across all 4 corners `(0,0),(0,1),(1,0),(1,1)` and open faces | `[propext, Quot.sound]` |
| `poc11_quot_parity_zero_ne_one` & `poc11_quot_parity_no_path` | Non-trivial mod-2 `Nat` quotient separates `quotIn 0` from `quotIn 1` with no connecting path | `[propext, Quot.sound]` |
| `PushoutRel.res` | Full restriction stability of mutual `PushoutRel`/`PushoutExp` across `inlP`, `inrP`, `glueP`, `fhcom`, `coh_exp` | `[propext, Quot.sound]` |
| `coePushoutGlue_at_{zero,one,refl}` | Exact small-step boundary verification of Cavallo–Harper's 1-`fhcom` `coePushout` glue formula | `[propext, Quot.sound]` / `[propext]` |
| `poc11_pushout_empty_inl_ne_inr` | `Pushout Unit Unit Empty` separates `inlP tt` from `inrP tt` | `[propext, Quot.sound]` |
| `poc11_pushout_s1_glue_winding_distinct` | `Pushout Unit Unit Bool` separates `glueP true` from `glueP false` via 1-cochain winding | `[propext, Quot.sound]` |

---

## Gate decision & sequencing

- **Clears `M10.0` gate:** Land `F6a` (`Quot A R`) and `F6b` (`Pushout A B C f g`) **sequentially** to keep incremental diffs reviewable and unblock Quince-convergence algebra/analysis immediately:
  1. **`M10.1`:** `F6a` Set Quotients Core (`Syntax`, `Rules`, `Kernel` `L1`–`L5`, `Model` `Kan/Quot` + `Interp/Quot` + `quot_empty_rel_disjoint` / `quot_parity_zero_ne_one`, `Extract`, `Audit`).
  2. **`M10.2`:** `F6a` `V1` + `V2` Front End, adversarial `Validate.lean` bypass suite, and zero-assumption `examples/v2/Quotient.fj` (`isSetQuot`, `quotInd`, quotient effectiveness, quotient `ℤ := Quot (Nat * Nat) (~)`, ring laws, certified extraction).
  3. **`M10.3`:** `V2` Named Structures (`structure` / `extends` / `.field` elaborated strictly to nested `Σ`, verified in `Validate.lean` with adversarial red-team suite) + `examples/v2/Algebra.fj` (order/algebra refinement hierarchy over `V2.Quotient`).
  4. **`M10.4`:** `F6b` Homotopy Pushouts (`Pushout A B C f g`) Core + Front End + `pushout_empty_inl_ne_inr` / `pushout_bool_loop_ne_refl` + `examples/v2/Pushout.fj` (Joins, Wedges, Cofibers, `Susp A ≃ Pushout Unit Unit A`, `S³ := Join S¹ S¹`).
