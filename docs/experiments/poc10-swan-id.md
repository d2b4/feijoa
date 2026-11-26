# PoC 10: Swan's Identity Type (`Id A a₀ a₁`) with Strict Judgmental `J`

- **Date:** 2026-11-24
- **Milestone / Gate:** Phase 6c (`F5c` — `M6.11` entry gate before modifying `Feijoa/Syntax/`).
- **Replay:** not retained. The spike was compiled outside the repository and never committed, so the counts and timings below are a project report that cannot be replayed (recorded by the 2026-11-26 review, defect `D11`). The results that matter are re-established by the mainline theorems the gated milestone pins.
- **Decision record:** Updates [ADR-13](../decisions.md#adr-13-pathp-first-swans-id-promoted-to-f5c) and locks [docs/design/rule-sheet.md](../design/rule-sheet.md#7-fragment-f5c-swans-identity-type-id-a-a₀-a₁-with-judgmental-j).

## Question & Risks Targeted

Standard cubical `PathP` satisfies path induction (`J`) only up to a higher path because `coe` over an arbitrary (possibly non-regular, e.g. `S¹`/`Susp`/`Trunc`) type family does not compute judgmentally to the identity on a constant line. Promoting Swan's identity type (`Id A a₀ a₁`) to mainline `F5c` faces four architectural risks:

1. **No `Cof`-valued terms:** Adding a term-level cofibration projection (`isRefl : Id → Cof`) would contaminate `Feijoa/Kernel/Cof.lean`'s decidable entailment (`entailsDec`). How does `com` in `Id` stay total, `DSub`-stable, and regularity-collision-free without putting terms inside `Cof`?
2. **Strict judgmental `J` on non-regular motives:** Does `idRec A a₀ C d (reflId a₀)` reduce strictly to `d` even when `C` is a non-regular family (`S¹`, `Susp`, `Trunc`, `U l`)?
3. **Zero dependent syntax casts & zero `tsubst3`/`tsubst4`:** Can `idRec` reuse existing `TSub.pair2` (`Ty.tsubst2`) and well-scoped `Fin d`, `Fin n` with 0 casts?
4. **Constructive Kripke PER model (`[propext, Quot.sound]`):** Does `IdRel`/`IdExp` satisfy determinism (`step_det`), symmetry, transitivity, and `DSub`-restriction (including `fhcom` collapse on `r = r'` and `φ = ⊤`) cleanly inside `Feijoa/Model/` without `Classical.choice` or Mathlib?

## Ephemeral Lean `4.36.0` Verification Spike

Verified in a standalone Lean `4.36.0` file importing `Feijoa.Syntax.{Dim,Cof}` and `Feijoa.Rules.Cof` (retiring trial code upon recording this report per the PoC lifecycle):

1. **Minimal core syntax (1 `Ty` + 4 `Tm`, 0 casts):**
   - `Ty.id (A : Ty d n) (a0 a1 : Tm d n)` (`hasFhcom = true`, `isDiscreteHead = false`, `isF2Skeleton = true`).
   - `Tm.idIn (φ : Cof d) (p : Tm d n)` (with `reflId a := idIn .ctop (.plam a.dshift)` — no extra core constructor).
   - `Tm.idRec (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm e : Tm d n)` (motive `C` in `(Γ, y : A, q : Id A↑ a0↑ y)`, reusing existing `TSub.pair2`).
   - `Tm.coeId (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (b : Tm d n)` (mirroring `coeSusp`/`coeTrunc`).
   - `Tm.cId (a a0 a1 : Tm d n)` (universe code at `U l`).
2. **Exact boundary cofibration laws (`[propext, Quot.sound]`):**
   - `idRec_cof_at_zero`: `(φ↑ ∨ i = 0)[0/i]` evaluates to `true` (`⊤`), so `q(0) ≡ reflId a₀`.
   - `idRec_cof_at_one`: `(φ↑ ∨ i = 0)[1/i]` is cofibrantly equivalent to `φ`, so `q(1) ≡ idIn φ p`.
   - `idRec_cof_under_phi`: under `φ`, `φ↑ ∨ i = 0` holds, so `q(i) ≡ reflId a₀`.
   - `idRec_overlap_entails_phi`: `(φ↑↑ ∨ i = 0) ∧ (i = 1)` entails `φ`, discharging the `split` overlap in `h(i, j)` without De Morgan connections.
   - `coeId_cof_refl` & `coeId_cof_implies`: `(r = r') ∧ φ` collapses to `φ` whenever `r = r'` (matching `coeId_refl` with zero regularity collision) and entails both `r = r'` and `φ` (justifying constancy of `coeIdIdInReduct`'s path under `(r = r') ∧ φ`).
3. **Deterministic operational semantics & strict 2-step judgmental `J` (`[propext]`):**
   - Proved `mstep_det` across all 12 `Id`/`com`/`fhcom`/`coeId`/`idRec` step rules (mutually disjoint guards on `r = r'`, `cofEvalId φ`, `idIn`, and irreducible `fhcom`).
   - Proved `strict_J_beta_s1`: `idRec A a₀ S¹ d (reflId a₀)` steps via `idRec_idIn` followed immediately by `com_face` (`φ = ⊤`) straight to `d` — **strict judgmental `J` β-reduction even on non-regular motive `S¹`**.
4. **Constructive `IdRel`/`IdExp` Kripke PER (`[propext, Quot.sound]`):**
   - Factoring `IdRel` and `IdExp` as a `mutual inductive` (mirroring `SuspRel`/`SuspExp` and `TruncRel`/`TruncExp`) avoids Lean's nested-inductive `Exists` rejection.
   - Proved `idRel_sym`, `idRel_trans`, and `idRel_res` (including `fhcom_id_refl` and `fhcom_id_face` collapse under `DSub`) strictly within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorry`.

## Locked Decision (`M6.11` Cleared)

Adopt the `coeId` + `fhcom` + `idIn` + `idRec` (`J`) + `cId` design in `M6.12`–`M6.14`:
- Reuses `F2`'s cofibration conjunction `∧` (ADR-08) and `F5`'s dedicated-coercion architecture (`com_id` → `fhcom` + `coeId`, avoiding both `Cof`-in-`Tm` and regularity collisions).
- Reuses `TSub.pair2` (`Ty.tsubst2`) with **0 dependent syntax casts**.
- Enables `Id` proof erasure in `Feijoa/Extract/` (`eraseShape (.id _ _ _) = .erased`, `isF2Skeleton = true`), constructive `id_bool_disjoint` and Martin-Löf **`id_s1_not_uip` (failure of UIP for strict-`J` `Id`)** in `Feijoa/Model/`, and zero-assumption `examples/v2/Identity.fj` (`J_beta` by `rfl`, `Id A a b ≃ PathP (_. A) a b`, and certified native extraction through `Id` + `J` + `ua`).
