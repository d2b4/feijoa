# PoC 8 Report: Parameterized Higher Inductive Types (`Susp A`, `Trunc A`) & Constructive `π₂(S²) ≠ 0`

- **Date:** 2026-11-23
- **Artifact:** Ephemeral standalone Lean `4.36.0` verification spike (compiled against mainline `Feijoa.Syntax.Cof`, `Feijoa.Kernel.Cof`, and `Feijoa.Model.Presheaf`, strictly Mathlib-free, retired after recording results per [organization.md](../organization.md#proof-of-concept-poc-lifecycle))
- **Replay:** not retained. The spike was compiled outside the repository and never committed, so the counts and timings below are a project report that cannot be replayed (recorded by the 2026-11-26 review, defect `D11`). The results that matter are re-established by the mainline theorems the gated milestone pins.
- **Gated milestones / decisions:** Phase 6 (`F5` Higher HITs: `M6.0`–`M6.4`), Risk `R1`, [Q1](../research-log.md#active-research-questions), [docs/design/rule-sheet.md](../design/rule-sheet.md#5-fragment-f5-parameterized-higher-inductive-types-susp-a-and-trunc-a)
- **Status:** **Concluded — clears `M6.0` gate with two decisive core-calculus design locks (`coeSusp`/`coeTrunc` + unconditional `com_susp`/`com_trunc`, and `PathP`-encoded `truncSqTy`).** All 6 constructive metatheory lemmas compiled cleanly in Lean `4.36.0` strictly within **`[propext, Quot.sound]`** (zero `Classical.choice`, zero `sorryAx`, zero Mathlib, zero dependent syntax casts).

---

## Core risks targeted

Unlike `S¹` (`F4`, non-parameterized, closed type former), parameterized HITs (`Susp A` and `Trunc A`) introduce three novel metatheory hazards for Feijoa's Cartesian cubical kernel and Kripke presheaf PER model:

1. **Coercion vs. `fhcom` regularity collision on parameterized HITs (`Susp S¹`):**
   - In `F4`, `S1Rel` does **not** satisfy constant-line regularity (`com S1 0 1 ⊥ abort base` is canonical `fhcom`, not `S1Rel`-equal to `base`).
   - Consequently, `Susp A` cannot have both a constant-`A` `com_fhcom` rule and a general `com_susp` decomposition (`fhcom ... (coe u) (coe b)`), because for constant `Susp S¹`, `coe (_. Susp S¹) 0 1 (merid base i) = merid (com S1 0 1 ⊥ abort base) i ≠ merid base i`.
   - Adding a syntactic side condition `φ ≠ ⊥` to a declarative `TmEq` rule is also forbidden because `(i = j)⟨0/i, 1/j⟩ = (0 = 1) = ⊥` breaks dimension-substitution stability (`Stability.lean`).
2. **Eliminator binder explosion for `truncRec`:**
   - A naive `truncRec` with a 4-term-binder, 1-dim-binder `squash` branch would require `TSub.lift4` / `tsubst4` across `Syntax/`, `Rules/`, `Kernel/`, and `Model/`.
3. **Constructive `π₂(S²) ≠ 0` (2-cell separation on `Susp S¹`) without `Classical.choice` or Mathlib:**
   - `S¹` (`M4.3`, `M4.7a`) used 1-cochains (`S1Eval : Vert k → Int`) to separate `loop` from `refl` and rule out UIP.
   - Proving `π₂(S²) ≠ 0` (`¬ ∃ q : Path³ (Susp S¹) surf refl`) requires a **2-cocycle** invariant (`SimpCocycle2`) closed under `merid` (cup product with `S1Eval`) AND **all 16 monotone `(r, r')` `fhcom` prism directions** (forward, reverse, diagonal, degenerate), plus a 3-cube boundary contradiction (`kuhn_cube3_boundary_zero`).

---

## Findings and concrete design locks for `M6.1`–`M6.4`

### 1. Dedicated `coeSusp` / `coeTrunc` + unconditional `com_susp` / `com_trunc` (Cavallo–Harper 2019 / Angiuli et al. 2021)

- Keep `fhcom (Susp A)` and `fhcom (Trunc A)` as **canonical** values in `SuspRel` / `TruncRel` (restricting `Step.fhcom_to_com` in `Feijoa/Model/Step.lean` away from `.susp`/`.trunc`, adding direct `Step.fhcom_susp_{refl,face}` and `Step.fhcom_trunc_{refl,face}`, and splitting `Ty.hasFhcom` (`true` for `.susp`/`.trunc` as well as discrete heads) from `Ty.isDiscreteHead` (`false` for `.susp`/`.trunc`, keeping `com_fhcom` restricted to genuinely discrete types)).
- Add dedicated coercion constructors **`Tm.coeSusp A r r' b`** and **`Tm.coeTrunc A r r' b`** with unconditional `DSub`-stable decomposition rules:
  ```text
  com (i. Susp A) r r' φ (i. u) b
    ≡ fhcom (Susp A⟨r'/i⟩) r r' φ
        (j. coeSusp (i. A[wk1]) j r'↑ u)
        (coeSusp (i. A) r r' b)
  ```
  (and identically for `com_trunc` via `coeTrunc`).
- Check endpoint/face coherence:
  - At `r = r'`, `fhcom_refl` → `coeSusp A r r b` → `b` (matching `com_refl`).
  - Under `φ`, `fhcom_face` → `coeSusp A r' r' (u⟨r'⟩)` → `u⟨r'⟩` (matching `com_face`).
  - At `j = r` under `φ`, `coeSusp A r r' (u⟨r⟩) ≡ coeSusp A r r' b` (valid `fhcom` tube/cap match).
- `coeSusp` / `coeTrunc` compute structurally on `r = r'`, point/path constructors (transporting payloads via `coe A r r' a := com A r r' ⊥ abort a`), and `fhcom` (pushing `coeSusp`/`coeTrunc` into tube & cap without requiring regularity on `A`).
- Zero side conditions, 100% `DSub`-stable, 100% deterministic `Step_det`.

### 2. Zero-`tsubst4` binder-minimal `suspRec` and `truncRec`

- **`suspRec C n s m x`:** `m : Tm (d + 1) (n + 1)` lives in `(Φ↑, Γ↑, a : A↑)` of type `C↑[TSub.suspMerid]` (`0 ↦ merid (var 0) (var 0)`, `j+1 ↦ var (j+1)`), with endpoints `m⟨0⟩ ≡ n.tshift` and `m⟨1⟩ ≡ s.tshift` in `(Φ, Γ, a : A)`.
- **`truncRec C f sq x`:** `f : Tm d (n + 1)` lives in `(Φ, Γ, a : A)` of type `C[TSub.inTruncSub]`, and **`sq : Tm d n`** has the closed `Π`/`PathP` type
  ```text
  truncSqTy A C :=
    Π (x : Trunc A) → Π (y : Trunc A) → Π (u : C[x]) → Π (v : C[y]) →
      PathP (i. C[squash x y i]) u v
  ```
  This requires **zero `n + 4` binders**, **zero `tsubst4`**, and automatically enforces both `squash` endpoints via `PathP` (`papp_zero` / `papp_one`).

### 3. Verified constructive 2-cocycle lemmas for `π₂(S²) ≠ 0` (`[propext, Quot.sound]`)

The PoC 8 spike proved all six key model building blocks constructively in Lean `4.36.0`:

| Lemma | Statement verified in spike | Axioms (`#print axioms`) |
| --- | --- | --- |
| `evalDSub_mono` | Every Cartesian cube map `τ : DSub m k` is monotone under bitwise `vertLe` on `Vert k := Fin k → Bool` | `[]` (no axioms) |
| `finVertPair_choice` | Constructive finite choice on vertex pairs `(u, v) : Vert k × Vert k` | `[propext, Quot.sound]` |
| `cocycleMerid` & `surf_square_eq_one` | Cup-product 2-cocycle `(α v - α u) * (ρ w - ρ v)` is closed (`d3 ω = 0`), shift-invariant under `α ↦ α + c`, vanishes at `r = 0, 1`, and evaluates to `+1` on `merid (loop i) j` | `[]` (`decide`) |
| `ordered_prism_all16` | For **all 16 monotone `(r, r')` pairs** (forward, reverse, diagonal, degenerate), ordered 2-triangle coboundary `η(x, y) := (bInt r'y - bInt ry) * Δ_lo - (bInt r'x - bInt rx) * Δ_hi` satisfies `Ω u0 v0 w0 - η vw + η uw - η uv = Ω u1 v1 w1` on ordered triples `u ≤ v ≤ w` | `[propext, Quot.sound]` |
| `kuhn_cube3_boundary_zero` & `no_3cube_surf_to_refl` | 6-tetrahedron Kuhn triangulation of `I³` proves no closed 3-cube 2-cocycle has face `x = 0` equal to `+1` (`surf`) and the remaining 5 faces `0` — establishing `π₂(S²) ≠ 0` (`¬ ∃ q : Path³ (Susp S¹) surf refl`) | `[propext, Quot.sound]` |
| `poc8_trunc_empty_empty` & `poc8_susp_empty_north_ne_south` | Parameterized `TruncRel` / `SuspRel` separation witnesses (`Trunc Empty` empty; `Susp Empty` `north ≠ south`) | `[]` / `[propext]` |

> **Subtle sign/orientation lesson captured before mainline:** Naive prism formulas work on `0 → 1` but fail on reverse `1 → 0` and diagonal `i → 0` directions. Restricting `SimpCocycle2` to ordered chains `u ≤ v ≤ w` (preserved by `evalDSub_mono`) and using the two ordered triangles `Δ_lo = ((0,0),(1,0),(1,1))` and `Δ_hi = ((0,0),(0,1),(1,1))` with signed coboundary `η := (bInt r'y - bInt ry) * Δ_lo - (bInt r'x - bInt rx) * Δ_hi` handles all 16 monotone `(r, r')` combinations uniformly with exact uniqueness on ordered triples (no `CoEq` quotient required).

---

## Gate decision

- **Clears `M6.0` gate:** Proceed into `M6.1`–`M6.4` in four vertical slices:
  1. `M6.1`: `Susp A` core (`Syntax`, `Rules`, `Kernel`, `Model`, `Extract`, `Audit`), proving `susp_empty_north_ne_south`, `susp_s1_surf_ne_refl`, and `susp_s1_surf_refl_path_empty` (`π₂(S²) ≠ 0`) strictly within `[propext, Quot.sound]`.
  2. `M6.2`: `Susp A` `V1` + `V2` front end (including `match` & `cases`/`induction` + adversarial `Validate.lean` tests), zero-assumption `examples/v2/Suspension.fj` (`Susp Empty ≃ Bool`, `Susp Bool ≃ S¹`, `S² := Susp S¹`, `surf`, `coeSusp` along `uaNeg`), and static extraction.
  3. `M6.3`: `Trunc A` core (`Syntax`, `Rules`, `Kernel`, `Model`, `Extract`, `Audit`), proving `trunc_empty_empty` and `trunc_no_choice_bool` strictly within `[propext, Quot.sound]`.
  4. `M6.4`: `Trunc A` `V1` + `V2` front end + adversarial `Validate.lean` tests, zero-assumption `examples/v2/Truncation.fj` (`isPropTrunc`, `truncElim`, `truncMap`, `truncIdem`, `truncEmpty`, `Exists`), benchmarks, and Phase 6 closeout.
