# PoC 9 Report: Declaration-Level Universe Polymorphism (`Lvl`, Sound+Complete Order Decider & Ground `eval0` Model Bridge)

- **Date:** 2026-11-24
- **Artifact:** Ephemeral standalone Lean `4.36.0` verification spike (strictly Mathlib-free, retired after recording results per [organization.md](../organization.md#proof-of-concept-poc-lifecycle))
- **Replay:** not retained. The spike was compiled outside the repository and never committed, so the counts and timings below are a project report that cannot be replayed (recorded by the 2026-11-26 review, defect `D11`). The results that matter are re-established by the mainline theorems the gated milestone pins.
- **Gated milestones / decisions:** Phase 6b (`F5b` Universe Polymorphism: `M6.6`–`M6.9`), Risk `R2`, [ADR-06](../decisions.md#adr-06-binder-representation-in-core-syntax), [ADR-10](../decisions.md#adr-10-predicative-tarski-universes-with-level-indexed-codes-explicit-lifts--declaration-level-polymorphism), [docs/design/rule-sheet.md](../design/rule-sheet.md#6-fragment-f5b-declaration-level-universe-polymorphism-m66m69)
- **Status:** **Concluded — clears `M6.6` gate with four clean design locks (`Lvl` without 3rd AST index, sound+complete normal-form `leDec`/`eqDec`/`ltDec`, heterogeneous `cSum`/`cPi`/`cSigma` at `lmax` + library `Lift.{u, v}`, and binary ground-`eval0` semantic model bridge).** All 9 metatheory lemmas and 17 symbolic/concrete `#guard`s compiled cleanly in Lean `4.36.0` strictly within **`[propext, Quot.sound]`** (zero `Classical.choice`, zero `sorryAx`, zero Mathlib, zero dependent syntax casts).

---

## Core risks targeted

Adding universe polymorphism (`def refl.{u}`, `def Equiv.{u, v}`, `ua.{u}` at any universe `U u`) to an 83k-LOC verified cubical prover introduces four architectural hazards:

1. **Third AST index explosion (`Ty u d n` / `Tm u d n`):** Adding a third `Nat` index `u` to `Ty`/`Tm`/`Ctx` would touch every signature across `Syntax/`, `Rules/`, `Kernel/`, `Model/`, and `Extract/` even though **no expression former binds a universe level variable** (only top-level `Decl` binds `levelParams : Nat`).
2. **Level equality & inequality decision (`U (max u v) ≡ U (max v u)`, `cU (max (succ u) v) u`):** Ad-hoc syntactic matching fails associativity/commutativity/idempotence/distributivity of `succ`/`max`, whereas arbitrary inequality constraints require constraint contexts and solvers.
3. **Heterogeneous universe codes & cross-level lifts:** `Equiv.{u, v} (A : U u) (B : U v)` needs `cPi`/`cSigma`/`cSum` to combine `U u` and `U v` into `U (max u v)` without duplicating the 16 `lift_c*` reduction rules into a second core lift primitive.
4. **Kripke presheaf PER model churn:** Threading an environment `ρ : Nat → Nat` through `Step.lean`, `Universe.lean`, and all 7 `Kan/*.lean` files would cause large avoidable churn; moreover, `Step.const_delta` produces syntactic `lmax (ofNat 2) (ofNat 1)` terms that do not syntactically equal `ofNat 2`.

---

## Findings and concrete design locks for `M6.7`–`M6.9`

### 1. Declaration-scoped `Lvl` with zero 3rd-index churn (`Feijoa/Syntax/Lvl.lean`)

- Keep `Ty d n` and `Tm d n` at their exact 2-index signatures (`0` dependent casts, `0` changes to `DSub`/`TRen`/`TSub`).
- Replace `Nat` universe levels in `Ty.u`, `Tm.{cEmpty,cUnit,cBool,cNat,cU,cS1}` with `Lvl`:
  ```lean
  inductive Lvl where
    | zero | succ (l : Lvl) | lmax (l₁ l₂ : Lvl) | lvar (i : Nat)
    deriving DecidableEq, Repr
  ```
  (Constructor named `lmax` to avoid clashing with `Max.max` inside `namespace Lvl`.)
- Extend `Decl` with `levelParams : Nat := 0` and `Tm.const (c : DeclId) (ls : List Lvl)` (`ls = []` for all monomorphic `F1`–`F5` declarations). Enforce decidable `Lvl.inScope decl.levelParams` on `Decl` in `SigWf.snoc` and `checkDecl`.
- Define `Lvl.lmap (f : Nat → Lvl)` as the primitive substitution (`lsubst ls := lmap (fun i => ls.getD i .zero)`), giving 1-line commutation with `dsubst`/`tren`/`tsubst` and a modular `Feijoa/Rules/Stability/LSubst.lean` stability proof.

### 2. Sound & complete normal-form level decider (`[propext, Quot.sound]`, zero constraints)

- Semantic relations `Lvl.Le a b := ∀ ρ, a.eval ρ ≤ b.eval ρ`, `Lvl.Eqv a b := ∀ ρ, a.eval ρ = b.eval ρ`, `Lvl.Lt a b := ∀ ρ, a.eval ρ < b.eval ρ` are 1-line stable under `Lvl.subst`.
- Normalize every `l : Lvl` to `(c, vs) : Nat × List (Nat × Nat)` denoting `max c (max_{(i, k) ∈ vs} (ρ i + k))`. Then `leDec a b` checks `c_a ≤ max c_b (floorVars v_b)` and `∀ (i, k) ∈ v_a, ∃ (i, m) ∈ v_b, k ≤ m`, using a constructive spike valuation `ρ j := if j = i then floorB + k + 1 else 0` to prove completeness and constructive counterexample extraction (`exists_ne_of_not_eqv`) without `Classical.choice`.

### 3. Heterogeneous `cSum`/`cPi`/`cSigma` at `lmax` + library `Lift.{u, v}`

- Generalize `cSum`, `cPi`, and `cSigma` to take `a : U l₁`, `b : U l₂` and inhabit `U (.lmax l₁ l₂)` (backwards-compatible when `l₁ = l₂` via `TyEq.u_cong : Lvl.Eqv (.lmax l l) l`, and `lift_cPi`/`cSigma`/`cSum` hold cleanly because `succ (max l₁ l₂) = max (succ l₁) (succ l₂)`).
- Keep existing 1-step `Tm.lift a : U (.succ l)` untouched (zero duplicated `lift_c*` rules); arbitrary cross-level lifting `U u → U (max u v)` is definable directly in `.fj` libraries as `def Lift.{u, v} (A : U u) : U (max u v) := cSigma (_ : A) * cUnit v` with 3-line `liftEquiv.{u, v} : Equiv.{u, max u v} A (Lift.{u, v} A)`.
- Add semantic level congruence rules `TyEq.u_cong`, `TmEq.const_cong` (`Lvl.ListEqv ls₁ ls₂`), and `TmEq.c{Empty,Unit,Bool,Nat,S1,U}_cong` so `convNeut`/`convTm` equate opaque polymorphic constants and base codes up to `Lvl.Eqv`.

### 4. Binary ground-`eval0` bridge for `Feijoa/Model/` (zero `Kan/*` rewrite)

- In `Feijoa/Model/Step.lean`, `const_delta` substitutes syntactically (`body.lsubst ls`).
- In `Feijoa/Model/Universe.lean`, evaluate closed universe levels via `Lvl.eval0 : Lvl → Nat := Lvl.eval (fun _ => 0)` — requiring **zero `ρ` parameter** in `Step.lean`, `Universe.lean`, or `Kan/{Base,PiSigmaPath,Glue,Equations,Susp,Trunc}.lean`!
- In `Feijoa/Model/Interp/`, quantify `SigOk` and `interp_*` over **pairs of ground level maps `f₁, f₂ : Nat → Lvl`** satisfying `∀ i, (f₁ i).inScope 0 = true ∧ (f₂ i).inScope 0 = true ∧ (f₁ i).eval0 = (f₂ i).eval0`. By `lmap_comp`, `(body.lsubst ls).lmap f = body.lmap (fun i => (ls.getD i .zero).lmap f)` holds syntactically, and `eval0_lmap_list_ext` discharges `const_cong`, `u_cong`, and `c*_cong` in one line each!

### Verified PoC 9 spike lemmas (`Lean 4.36.0`)

| Lemma | Statement verified in spike | Axioms (`#print axioms`) |
| --- | --- | --- |
| `Lvl.leDec_iff` | `leDec a b = true ↔ Le a b` (sound & complete across all `ρ : Nat → Nat`) | `[propext, Quot.sound]` |
| `Lvl.eqDec_iff` / `Lvl.ltDec_iff` | `eqDec a b = true ↔ Eqv a b` and `ltDec a b = true ↔ Lt a b` | `[propext, Quot.sound]` |
| `Lvl.eval_subst` / `inScope_subst` / `subst_comp` | Exact evaluation, scoping, and composition laws for `Lvl.subst` | `[propext]` |
| `Lvl.exists_ne_of_not_eqv` | Constructive counterexample valuation `¬ Eqv a b → ∃ ρ, a.eval ρ ≠ b.eval ρ` (for `universe_level_disjoint`) | `[propext, Quot.sound]` |
| `Lvl.eval0_lmap_ext` / `eval0_lmap_list_ext` | Binary ground-`eval0` agreement preserved across `Lvl.Eqv` and `ListEqv` | `[propext, Quot.sound]` |

---

## Gate decision

- **Clears `M6.6` gate:** Proceed into `M6.7`–`M6.9`:
  1. `M6.7`: `F5b` Core, Rules, Kernel (`L1`–`L5`), Model (`eval0` + binary ground-map `Interp`), Extract (ground level instantiation), and `Audit.lean` (including upgraded `universe_level_disjoint` for arbitrary `Lvl` + polymorphic `Sig` consistency).
  2. `M6.8`: `V1` + `V2` front end (`.{u, v}` declarations, `U (max u v)`, automatic `V2` level-meta inference, verified `Validate.lean` checks + 6 adversarial universe-tampering bypass regressions).
  3. `M6.9`: Polymorphic `examples/v2/UniversePoly.fj` (polymorphic `refl`/`Equiv.{u, v}`/`haEquiv.{u, v}`/`ua.{u}`/`Lift.{u, v}`, **`ua.{1}` on `U 0`**, certified native C extraction through polymorphic univalence), `tests/extraction.sh`, `scripts/bench.sh`, and Phase 6b closeout.
