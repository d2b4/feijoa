import Feijoa.Kernel.Check
import Feijoa.Kernel.Conv.Mono

/-!
# Layer `L5`: Fuel Monotonicity & Annotated Bidirectional Completeness (`Feijoa.Kernel.Complete`)

Proves the Layer `L5` quality guarantees for the verified `F1`–`F5c` cubical kernel:

1. **Full Fuel Monotonicity (`OutcomeLe`):**
   `checkTyWf_mono`, `bidir_mono`, `inferType_mono`, `checkType_mono`,
   `checkDecl_mono`, `checkSig_mono` (building on `whnfTy_mono`, `whnfTm_mono`,
   `convTy_mono`, `convTm_mono`, `convNeut_mono`). Increasing the fuel budget
   preserves every already-decided `.ok` value and `.error` diagnostic while
   allowing `.outOfFuel` outcomes to resolve.
2. **Fuel-Free Bidirectional Specification & Completeness:**
   Inductive fuel-free relations `BidirTyWf`, `BidirSynth`, `BidirCheck`,
   `BidirDecl`, and `BidirSig` parameterized by fuel-free algorithmic
   normalization/conversion (`WhnfTyOk`, `ConvTyOk`, `ConvTmOk`), together with:
   - `checkTyWf_complete`, `inferType_complete`, `checkType_complete`,
     `checkDecl_complete`, `checkSig_complete` (`BidirSig S → ∃ fuel, checkSig fuel S = .ok ()`),
   - `BidirTyWf_sound`, `BidirSynth_sound`, `BidirCheck_sound`,
     `BidirDecl_sound`, `BidirSig_sound` (`BidirSig S → SigWf S`).
3. **Conversion-Free Canonical β-Normal Completeness:**
   Purely syntactic `CanonTy`, `CanonSynth`, `CanonCheck`, `CanonDecl`, and
   `CanonSig` (with zero `WhnfTyOk`/`ConvTyOk`/`ConvTmOk` premises) embedded
   into `Bidir*`, yielding `canonSig_complete : CanonSig S → ∃ fuel, checkSig fuel S = .ok ()`.
4. **Formal Bidirectional Annotation Boundary Witness:**
   `unannotated_beta_redex_hasType` and `unannotated_beta_redex_uncheckable`
   prove that `fst (pair zero zero)` is declaratively well-typed in `HasType`
   yet rejected with `.error .cannotInfer` for every `fuel : Nat`, whereas its
   annotated counterpart checks cleanly (`annotated_beta_redex_checkable`).

All definitions and proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Checker Fuel Monotonicity -/

section Algorithms

-- The ways of evaluating on the two sides.
variable {w₁ w₂ : GlueCmp} [GlueCmp.Le w₁ w₂]

theorem finish_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (expected : Option (Ty d n)) (inferred : Ty d n) :
    OutcomeLe (finish (cmp := w₁) f₁ S Φ Γ expected inferred) (finish (cmp := w₂) f₂ S Φ Γ expected inferred) := by
  cases expected with
  | none => exact .refl _
  | some E =>
      simp only [finish]
      exact (convTy_le hle S Φ Γ inferred E).bind fun _ => .refl _

theorem mapMismatchToLevel_mono {α : Type} {o₁ o₂ : CheckOutcome α}
    (h : OutcomeLe o₁ o₂) :
    OutcomeLe (mapMismatchToLevel o₁) (mapMismatchToLevel o₂) := by
  cases o₁ with
  | outOfFuel _ => trivial
  | ok a =>
      simp only [OutcomeLe] at h
      rw [h]; exact .refl _
  | error e =>
      simp only [OutcomeLe] at h
      rw [h]; exact .refl _

mutual
  theorem checkTyWf_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
      (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
      OutcomeLe (checkTyWf (cmp := w₁) f₁ S Φ Γ A) (checkTyWf (cmp := w₂) f₂ S Φ Γ A) := by
    match A with
    | .empty | .unit | .bool | .nat | .u _ | .s1 =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]
        dsimp only [checkTyWfStep]; exact .refl _
    | .sum A B =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        exact (checkTyWf_le hle S Φ Γ A).bind fun _ => checkTyWf_le hle S Φ Γ B
    | .pi A B =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        exact (checkTyWf_le hle S Φ Γ A).bind fun _ => checkTyWf_le hle S Φ (.snoc Γ A) B
    | .sigma A B =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        exact (checkTyWf_le hle S Φ Γ A).bind fun _ => checkTyWf_le hle S Φ (.snoc Γ A) B
    | .pathP A a0 a1 =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        refine (checkTyWf_le hle S Φ.dshiftFast Γ.dshiftFast A).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ a0 (some (A.dsubst1Fast .zero))).bind fun _ => ?_
        exact (bidir_le hle S Φ Γ a1 (some (A.dsubst1Fast .one))).map _
    | .el a =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        refine (bidir_le hle S Φ Γ a none).bind fun Ta => ?_
        exact (whnfTy_le hle S Φ Γ Ta).bind fun _ => .refl _
    | .glue φ T e B =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        refine (checkTyWf_le hle S (φ :: Φ) Γ T).bind fun _ => ?_
        refine (checkTyWf_le hle S Φ Γ B).bind fun _ => ?_
        exact (bidir_le hle S (φ :: Φ) Γ e (some (equivTyFast T B))).map _
    | .list A =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        exact checkTyWf_le hle S Φ Γ A
    | .susp A =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        exact checkTyWf_le hle S Φ Γ A
    | .trunc A =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        exact checkTyWf_le hle S Φ Γ A
    | .id A a0 a1 =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        refine (checkTyWf_le hle S Φ Γ A).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ a0 (some A)).bind fun _ => ?_
        exact (bidir_le hle S Φ Γ a1 (some A)).map _
    | .quot A R =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        refine (checkTyWf_le hle S Φ Γ A).bind fun _ => ?_
        exact checkTyWf_le hle S Φ (.snoc (.snoc Γ A) A.tshiftFast) R
    | .pushout A B C f g =>
        rw [checkTyWf_unfold (cmp := w₁), checkTyWf_unfold (cmp := w₂)]; dsimp only [checkTyWfStep]
        refine (checkTyWf_le hle S Φ Γ A).bind fun _ => ?_
        refine (checkTyWf_le hle S Φ Γ B).bind fun _ => ?_
        refine (checkTyWf_le hle S Φ Γ C).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ f (some (.pi C A.tshiftFast))).bind fun _ => ?_
        exact (bidir_le hle S Φ Γ g (some (.pi C B.tshiftFast))).map _

  theorem bidir_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
      (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) (expected : Option (Ty d n)) :
      OutcomeLe (bidir (cmp := w₁) f₁ S Φ Γ t expected) (bidir (cmp := w₂) f₂ S Φ Γ t expected) := by
    match t, expected with
    | .var x, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected (Γ.lookupFast x)
    | .const c ls, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        cases S.lookup c with
        | none => dsimp only; exact .refl _
        | some decl => exact .ite (finish_le hle S Φ Γ expected (decl.ty.lsubst ls).closedShiftFast) (.refl _)
    | .emptyRec C t, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ (.snoc Γ .empty) C).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ t (some .empty)).bind fun _ => ?_
        exact finish_le hle S Φ Γ expected (C.tsubst1Fast t)
    | .tt, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected .unit
    | .true, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected .bool
    | .false, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected .bool
    | .boolRec C t u0 u1, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ (.snoc Γ .bool) C).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ t (some .bool)).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ u0 (some (C.tsubst1Fast .true))).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ u1 (some (C.tsubst1Fast .false))).bind fun _ => ?_
        exact finish_le hle S Φ Γ expected (C.tsubst1Fast t)
    | .zero, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected .nat
    | .natLit _, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected .nat
    | .succ t, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ t (some .nat)).bind fun _ => ?_
        exact finish_le hle S Φ Γ expected .nat
    | .natRec C z s t, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ (.snoc Γ .nat) C).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ z (some (C.tsubst1Fast .zero))).bind fun _ => ?_
        refine (bidir_le hle S Φ (.snoc (.snoc Γ .nat) C) s (some (C.tsubstFast .natStep))).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ t (some .nat)).bind fun _ => ?_
        exact finish_le hle S Φ Γ expected (C.tsubst1Fast t)
    | .inl t, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        cases E' with
        | sum A _ => exact (bidir_le hle S Φ Γ t (some A)).map _
        | _ => dsimp only; exact .refl _
    | .inl _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .inr u, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        cases E' with
        | sum _ B => exact (bidir_le hle S Φ Γ u (some B)).map _
        | _ => dsimp only; exact .refl _
    | .inr _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .sumRec C u v t, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ t none).bind fun Tt => ?_
        refine (whnfTy_le hle S Φ Γ Tt).bind fun Tt' => ?_
        cases Tt' with
        | sum A B =>
            refine (checkTyWf_le hle S Φ (.snoc Γ (.sum A B)) C).bind fun _ => ?_
            refine (bidir_le hle S Φ (.snoc Γ A) u (some (C.tsubstFast .inlSub))).bind fun _ => ?_
            refine (bidir_le hle S Φ (.snoc Γ B) v (some (C.tsubstFast .inrSub))).bind fun _ => ?_
            exact finish_le hle S Φ Γ expected (C.tsubst1Fast t)
        | _ => dsimp only; exact .refl _
    | .lam A t, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withLamExpected]
        refine (checkTyWf_le hle S Φ Γ A).bind fun _ => ?_
        exact (bidir_le hle S Φ (.snoc Γ A) t none).map _
    | .lam A t, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withLamExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        split
        · next A' B' =>
            refine (checkTyWf_le hle S Φ Γ A).bind fun _ => ?_
            refine (convTy_le hle S Φ Γ A A').bind fun eq => ?_
            exact .ite ((bidir_le hle S Φ (.snoc Γ A) t (some B')).map _) (.refl _)
        · exact .refl _
    | .app f u, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ f none).bind fun Tf => ?_
        refine (whnfTy_le hle S Φ Γ Tf).bind fun Tf' => ?_
        split
        · next A B =>
            refine (bidir_le hle S Φ Γ u (some A)).bind fun _ => ?_
            exact finish_le hle S Φ Γ expected (B.tsubst1Fast u)
        · exact .refl _
    | .pair t u, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        split
        · next A B =>
            refine (bidir_le hle S Φ Γ t (some A)).bind fun _ => ?_
            exact (bidir_le hle S Φ Γ u (some (B.tsubst1Fast t))).map _
        · exact .refl _
    | .pair _ _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .fst p, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ p none).bind fun Tp => ?_
        refine (whnfTy_le hle S Φ Γ Tp).bind fun Tp' => ?_
        split
        · next A _ => exact finish_le hle S Φ Γ expected A
        · exact .refl _
    | .snd p, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ p none).bind fun Tp => ?_
        refine (whnfTy_le hle S Φ Γ Tp).bind fun Tp' => ?_
        split
        · next _ B => exact finish_le hle S Φ Γ expected (B.tsubst1Fast (.fst p))
        · exact .refl _
    | .plam t, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        cases E' with
        | pathP A a0 a1 =>
            refine (bidir_le hle S Φ.dshiftFast Γ.dshiftFast t (some A)).bind fun _ => ?_
            refine (convTm_le hle S Φ Γ (t.dsubst1Fast .zero) a0 (A.dsubst1Fast .zero)).bind fun ok0 => ?_
            exact .ite ((convTm_le hle S Φ Γ (t.dsubst1Fast .one) a1 (A.dsubst1Fast .one)).bind fun _ => .refl _) (.refl _)
        | _ => dsimp only; exact .refl _
    | .plam _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .papp p r, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ p none).bind fun Tp => ?_
        refine (whnfTy_le hle S Φ Γ Tp).bind fun Tp' => ?_
        cases Tp' with
        | pathP A _ _ => exact finish_le hle S Φ Γ expected (A.dsubst1Fast r)
        | _ => dsimp only; exact .refl _
    | .abort, some _ =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .abort, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .split φ t ψ u, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine .ite ?_ (.refl _)
        refine (bidir_le hle S (φ :: Φ) Γ t (some E)).bind fun _ => ?_
        refine (bidir_le hle S (ψ :: Φ) Γ u (some E)).bind fun _ => ?_
        exact (convTm_le hle S (φ :: ψ :: Φ) Γ t u E).bind fun _ => .refl _
    | .split _ _ _ _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .com A r r' φ t b, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ.dshiftFast Γ.dshiftFast A).bind fun _ => ?_
        refine (bidir_le hle S (φ.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast t (some A)).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ b (some (A.dsubst1Fast r))).bind fun _ => ?_
        refine (convTm_le hle S (φ :: Φ) Γ (t.dsubst1Fast r) b (A.dsubst1Fast r)).bind fun ok => ?_
        exact .ite (finish_le hle S Φ Γ expected (A.dsubst1Fast r')) (.refl _)
    | .fhcom A r _ φ t b, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine .ite ?_ (.refl _)
        refine (checkTyWf_le hle S Φ Γ A).bind fun _ => ?_
        refine (bidir_le hle S (φ.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast t (some A.dshiftFast)).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ b (some A)).bind fun _ => ?_
        refine (convTm_le hle S (φ :: Φ) Γ (t.dsubst1Fast r) b A).bind fun ok => ?_
        exact .ite (finish_le hle S Φ Γ expected A) (.refl _)
    | .ann t A, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ Γ A).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ t (some A)).bind fun _ => ?_
        exact finish_le hle S Φ Γ expected A
    | .cEmpty l, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected (.u l)
    | .cUnit l, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected (.u l)
    | .cBool l, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected (.u l)
    | .cNat l, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected (.u l)
    | .cU l j, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        exact .ite (finish_le hle S Φ Γ expected (.u l)) (.refl _)
    | .cSum a b, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ a none).bind fun Ta => ?_
        refine (whnfTy_le hle S Φ Γ Ta).bind fun Ta' => ?_
        split
        · next l1 =>
            refine (bidir_le hle S Φ Γ b none).bind fun Tb => ?_
            refine (whnfTy_le hle S Φ Γ Tb).bind fun Tb' => ?_
            split
            · next l2 => exact finish_le hle S Φ Γ expected (.u (.lmax l1 l2))
            · exact .refl _
        · exact .refl _
    | .cPi a b, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ a none).bind fun Ta => ?_
        refine (whnfTy_le hle S Φ Γ Ta).bind fun Ta' => ?_
        split
        · next l1 =>
            refine (bidir_le hle S Φ (.snoc Γ (.el a)) b none).bind fun Tb => ?_
            refine (whnfTy_le hle S Φ (.snoc Γ (.el a)) Tb).bind fun Tb' => ?_
            split
            · next l2 => exact finish_le hle S Φ Γ expected (.u (.lmax l1 l2))
            · exact .refl _
        · exact .refl _
    | .cSigma a b, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ a none).bind fun Ta => ?_
        refine (whnfTy_le hle S Φ Γ Ta).bind fun Ta' => ?_
        split
        · next l1 =>
            refine (bidir_le hle S Φ (.snoc Γ (.el a)) b none).bind fun Tb => ?_
            refine (whnfTy_le hle S Φ (.snoc Γ (.el a)) Tb).bind fun Tb' => ?_
            split
            · next l2 => exact finish_le hle S Φ Γ expected (.u (.lmax l1 l2))
            · exact .refl _
        · exact .refl _
    | .cPathP a a0 a1, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ.dshiftFast Γ.dshiftFast a none).bind fun Ta => ?_
        refine (whnfTy_le hle S Φ.dshiftFast Γ.dshiftFast Ta).bind fun Ta' => ?_
        split
        · next l =>
            refine (bidir_le hle S Φ Γ a0 (some (.el (a.dsubst1Fast .zero)))).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ a1 (some (.el (a.dsubst1Fast .one)))).bind fun _ => ?_
            exact finish_le hle S Φ Γ expected (.u l)
        · exact .refl _
    | .cGlue φ t e b, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ b none).bind fun Tb => ?_
        refine (whnfTy_le hle S Φ Γ Tb).bind fun Tb' => ?_
        split
        · next l =>
            refine (mapMismatchToLevel_mono (bidir_le hle S (φ :: Φ) Γ t (some (.u l)))).bind fun _ => ?_
            refine (bidir_le hle S (φ :: Φ) Γ e (some (equivTyFast (.el t) (.el b)))).bind fun _ => ?_
            exact finish_le hle S Φ Γ expected (.u l)
        · exact .refl _
    | .lift a, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ a none).bind fun Ta => ?_
        refine (whnfTy_le hle S Φ Γ Ta).bind fun Ta' => ?_
        split
        · next l => exact finish_le hle S Φ Γ expected (.u (.succ l))
        · exact .refl _
    | .glueTm φ U e B t a, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S (φ :: Φ) Γ U).bind fun _ => ?_
        refine (checkTyWf_le hle S Φ Γ B).bind fun _ => ?_
        refine (bidir_le hle S (φ :: Φ) Γ e (some (equivTyFast U B))).bind fun _ => ?_
        refine (bidir_le hle S (φ :: Φ) Γ t (some U)).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ a (some B)).bind fun _ => ?_
        refine (convTm_le hle S (φ :: Φ) Γ (.app (.fst e) t) a B).bind fun ok => ?_
        exact .ite (finish_le hle S Φ Γ expected (.glue φ U e B)) (.refl _)
    | .unglue φ e B g, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ Γ B).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ g none).bind fun Tg => ?_
        refine (whnfTy_le hle S Φ Γ Tg).bind fun Tg' => ?_
        refine .ite ?_ ?_
        · refine (bidir_le hle S (φ :: Φ) Γ e (some (equivTyFast Tg' B))).bind fun _ => ?_
          exact finish_le hle S Φ Γ expected B
        · cases Tg' with
          | glue φ' U' e' B' =>
              refine .ite ?_ (.refl _)
              refine (convTy_le hle S Φ Γ B' B).bind fun okB => ?_
              refine .ite ?_ (.refl _)
              refine (bidir_le hle S (φ :: Φ) Γ e (some (equivTyFast U' B))).bind fun _ => ?_
              refine (convTm_le hle S (φ' :: Φ) Γ e' e (equivTyFast U' B')).bind fun okE => ?_
              exact .ite (finish_le hle S Φ Γ expected B) (.refl _)
          | _ => dsimp only; exact .refl _
    | .nil, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        exact (whnfTy_le hle S Φ Γ E).bind fun _ => .refl _
    | .nil, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .cons hd tl, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        split
        · next A =>
            refine (bidir_le hle S Φ Γ hd (some A)).bind fun _ => ?_
            exact (bidir_le hle S Φ Γ tl (some (.list A))).map _
        · exact .refl _
    | .cons _ _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .listRec C z c xs, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ xs none).bind fun Txs => ?_
        refine (whnfTy_le hle S Φ Γ Txs).bind fun Txs' => ?_
        split
        · next A =>
            refine (checkTyWf_le hle S Φ (.snoc Γ (.list A)) C).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ z (some (C.tsubst1Fast .nil))).bind fun _ => ?_
            refine (bidir_le hle S Φ
              (.snoc (.snoc (.snoc Γ A) (.list A.tshiftFast)) C.listMotiveFast)
              c (some (C.tsubstFast .listStep))).bind fun _ => ?_
            exact finish_le hle S Φ Γ expected (C.tsubst1Fast xs)
        · exact .refl _
    | .cList a, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ a none).bind fun Ta => ?_
        refine (whnfTy_le hle S Φ Γ Ta).bind fun Ta' => ?_
        split
        · next l => exact finish_le hle S Φ Γ expected (.u l)
        · exact .refl _
    | .base, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected .s1
    | .loop _, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected .s1
    | .s1Rec C b l x, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ (.snoc Γ .s1) C).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ b (some (C.tsubst1Fast .base))).bind fun _ => ?_
        refine (bidir_le hle S Φ.dshiftFast Γ.dshiftFast l
          (some (C.dshiftFast.tsubst1Fast (.loop (.var 0))))).bind fun _ => ?_
        refine (convTm_le hle S Φ Γ (l.dsubst1Fast .zero) b (C.tsubst1Fast .base)).bind fun ok0 => ?_
        refine .ite (.refl _) ?_
        refine (convTm_le hle S Φ Γ (l.dsubst1Fast .one) b (C.tsubst1Fast .base)).bind fun ok1 => ?_
        refine .ite (.refl _) ?_
        refine (bidir_le hle S Φ Γ x (some .s1)).bind fun _ => ?_
        exact finish_le hle S Φ Γ expected (C.tsubst1Fast x)
    | .cS1 l, expected => rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]; exact finish_le hle S Φ Γ expected (.u l)
    | .north, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        exact (whnfTy_le hle S Φ Γ E).bind fun _ => .refl _
    | .north, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .south, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        exact (whnfTy_le hle S Φ Γ E).bind fun _ => .refl _
    | .south, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .merid a _, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        split
        · next A => exact (bidir_le hle S Φ Γ a (some A)).map _
        · exact .refl _
    | .merid _ _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .suspRec C nTerm sTerm m x, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ x none).bind fun Tx => ?_
        refine (whnfTy_le hle S Φ Γ Tx).bind fun Tx' => ?_
        split
        · next A =>
            refine (checkTyWf_le hle S Φ (.snoc Γ (.susp A)) C).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ nTerm (some (C.tsubst1Fast .north))).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ sTerm (some (C.tsubst1Fast .south))).bind fun _ => ?_
            refine (bidir_le hle S Φ.dshiftFast (.snoc Γ.dshiftFast A.dshiftFast) m
              (some (C.dshiftFast.tsubstFast .suspMerid))).bind fun _ => ?_
            refine (convTm_le hle S Φ (.snoc Γ A) (m.dsubst1Fast .zero) nTerm.tshiftFast
              (C.tsubst1Fast .north).tshiftFast).bind fun ok0 => ?_
            refine .ite (.refl _) ?_
            refine (convTm_le hle S Φ (.snoc Γ A) (m.dsubst1Fast .one) sTerm.tshiftFast
              (C.tsubst1Fast .south).tshiftFast).bind fun ok1 => ?_
            refine .ite (.refl _) ?_
            exact finish_le hle S Φ Γ expected (C.tsubst1Fast x)
        · exact .refl _
    | .coeSusp A r r' b, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ.dshiftFast Γ.dshiftFast A).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ b (some (.susp (A.dsubst1Fast r)))).bind fun _ => ?_
        exact finish_le hle S Φ Γ expected (.susp (A.dsubst1Fast r'))
    | .cSusp a, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ a none).bind fun Ta => ?_
        refine (whnfTy_le hle S Φ Γ Ta).bind fun Ta' => ?_
        split
        · next l => exact finish_le hle S Φ Γ expected (.u l)
        · exact .refl _
    | .inTrunc a, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        split
        · next A => exact (bidir_le hle S Φ Γ a (some A)).map _
        · exact .refl _
    | .inTrunc _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .squash x y _, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        split
        · next A =>
            refine (bidir_le hle S Φ Γ x (some (.trunc A))).bind fun _ => ?_
            exact (bidir_le hle S Φ Γ y (some (.trunc A))).map _
        · exact .refl _
    | .squash _ _ _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .truncRec C f sq x, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ x none).bind fun Tx => ?_
        refine (whnfTy_le hle S Φ Γ Tx).bind fun Tx' => ?_
        split
        · next A =>
            refine (checkTyWf_le hle S Φ (.snoc Γ (.trunc A)) C).bind fun _ => ?_
            refine (bidir_le hle S Φ (.snoc Γ A) f (some (C.tsubstFast .inTruncSub))).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ sq (some (truncSqTyFast A C))).bind fun _ => ?_
            exact finish_le hle S Φ Γ expected (C.tsubst1Fast x)
        · exact .refl _
    | .coeTrunc A r r' b, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ.dshiftFast Γ.dshiftFast A).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ b (some (.trunc (A.dsubst1Fast r)))).bind fun _ => ?_
        exact finish_le hle S Φ Γ expected (.trunc (A.dsubst1Fast r'))
    | .cTrunc a, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ a none).bind fun Ta => ?_
        refine (whnfTy_le hle S Φ Γ Ta).bind fun Ta' => ?_
        split
        · next l => exact finish_le hle S Φ Γ expected (.u l)
        · exact .refl _
    | .idIn φ p, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        cases E' with
        | id A a0 a1 =>
            refine (bidir_le hle S Φ Γ p (some (.pathP A.dshiftFast a0 a1))).bind fun _ => ?_
            exact (convTm_le hle S (φ.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast (.papp p.dshiftFast (.var 0)) a0.dshiftFast A.dshiftFast).bind fun _ => .refl _
        | _ => dsimp only; exact .refl _
    | .idIn _ _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .idRec A a0 C dTerm e, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ Γ A).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ a0 (some A)).bind fun _ => ?_
        refine (checkTyWf_le hle S Φ (.snoc (.snoc Γ A) (.id A.tshiftFast a0.tshiftFast (.var 0))) C).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ dTerm (some (C.tsubst2Fast a0 (Tm.reflIdFast a0)))).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ e none).bind fun Te => ?_
        refine (whnfTy_le hle S Φ Γ Te).bind fun Te' => ?_
        cases Te' with
        | id A' a0' a1 =>
            refine (convTy_le hle S Φ Γ A A').bind fun okA => ?_
            refine .ite (.refl _) ?_
            refine (convTm_le hle S Φ Γ a0 a0' A).bind fun ok0 => ?_
            refine .ite (.refl _) ?_
            exact finish_le hle S Φ Γ expected (C.tsubst2Fast a1 e)
        | _ => dsimp only; exact .refl _
    | .coeId A a0 a1 r r' b, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ.dshiftFast Γ.dshiftFast A).bind fun _ => ?_
        refine (bidir_le hle S Φ.dshiftFast Γ.dshiftFast a0 (some A)).bind fun _ => ?_
        refine (bidir_le hle S Φ.dshiftFast Γ.dshiftFast a1 (some A)).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ b (some (.id (A.dsubst1Fast r) (a0.dsubst1Fast r) (a1.dsubst1Fast r)))).bind fun _ => ?_
        exact finish_le hle S Φ Γ expected (.id (A.dsubst1Fast r') (a0.dsubst1Fast r') (a1.dsubst1Fast r'))
    | .cId a a0 a1, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ a none).bind fun Ta => ?_
        refine (whnfTy_le hle S Φ Γ Ta).bind fun Ta' => ?_
        split
        · next l =>
            refine (bidir_le hle S Φ Γ a0 (some (.el a))).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ a1 (some (.el a))).bind fun _ => ?_
            exact finish_le hle S Φ Γ expected (.u l)
        · exact .refl _
    | .quotIn a, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        cases E' with
        | quot A _ => exact (bidir_le hle S Φ Γ a (some A)).map _
        | _ => dsimp only; exact .refl _
    | .quotIn _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .quotEq a0 a1 rel _, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        cases E' with
        | quot A R =>
            refine (bidir_le hle S Φ Γ a0 (some A)).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ a1 (some A)).bind fun _ => ?_
            exact (bidir_le hle S Φ Γ rel (some (R.tsubst2Fast a0 a1))).map _
        | _ => dsimp only; exact .refl _
    | .quotEq _ _ _ _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .quotTrunc x y p q _ _, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        cases E' with
        | quot A R =>
            refine (bidir_le hle S Φ Γ x (some (.quot A R))).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ y (some (.quot A R))).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ p (some (.pathP (Ty.quot A R).dshiftFast x y))).bind fun _ => ?_
            exact (bidir_le hle S Φ Γ q (some (.pathP (Ty.quot A R).dshiftFast x y))).map _
        | _ => dsimp only; exact .refl _
    | .quotTrunc _ _ _ _ _ _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .quotRec C f eq tr x, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ x none).bind fun Tx => ?_
        refine (whnfTy_le hle S Φ Γ Tx).bind fun Tx' => ?_
        cases Tx' with
        | quot A R =>
            refine (checkTyWf_le hle S Φ (.snoc Γ (.quot A R)) C).bind fun _ => ?_
            refine (bidir_le hle S Φ (.snoc Γ A) f (some (C.tsubstFast .quotInSub))).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ eq (some (quotEqTyFast A R C f))).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ tr (some (quotSetTyFast A R C))).bind fun _ => ?_
            exact finish_le hle S Φ Γ expected (C.tsubst1Fast x)
        | _ => dsimp only; exact .refl _
    | .coeQuot A R r r' b, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ.dshiftFast Γ.dshiftFast A).bind fun _ => ?_
        refine (checkTyWf_le hle S Φ.dshiftFast (.snoc (.snoc Γ.dshiftFast A) A.tshiftFast) R).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ b (some (.quot (A.dsubst1Fast r) (R.dsubst1Fast r)))).bind fun _ => ?_
        exact finish_le hle S Φ Γ expected (.quot (A.dsubst1Fast r') (R.dsubst1Fast r'))
    | .cQuot a r, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ a none).bind fun Ta => ?_
        refine (whnfTy_le hle S Φ Γ Ta).bind fun Ta' => ?_
        split
        · next l1 =>
            refine (bidir_le hle S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshiftFast) r none).bind fun Tr => ?_
            refine (whnfTy_le hle S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshiftFast) Tr).bind fun Tr' => ?_
            split
            · next l2 => exact finish_le hle S Φ Γ expected (.u (.lmax l1 l2))
            · exact .refl _
        · exact .refl _
    | .inlP a, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        cases E' with
        | pushout A _ _ _ _ => exact (bidir_le hle S Φ Γ a (some A)).map _
        | _ => dsimp only; exact .refl _
    | .inlP _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .inrP b, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        cases E' with
        | pushout _ B _ _ _ => exact (bidir_le hle S Φ Γ b (some B)).map _
        | _ => dsimp only; exact .refl _
    | .inrP _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .glueP f g c _, some E =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep, withExpected]
        refine (whnfTy_le hle S Φ Γ E).bind fun E' => ?_
        cases E' with
        | pushout A B C fE gE =>
            refine (bidir_le hle S Φ Γ f (some (.pi C A.tshiftFast))).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ g (some (.pi C B.tshiftFast))).bind fun _ => ?_
            refine (bidir_le hle S Φ Γ c (some C)).bind fun _ => ?_
            refine (convTm_le hle S Φ Γ f fE (.pi C A.tshiftFast)).bind fun okF => ?_
            split
            · exact .refl _
            · refine (convTm_le hle S Φ Γ g gE (.pi C B.tshiftFast)).bind fun okG => ?_
              exact .refl _
        | _ => dsimp only; exact .refl _
    | .glueP _ _ _ _, none =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .pushoutRec M fl fr fg x, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ x none).bind fun Tx => ?_
        refine (whnfTy_le hle S Φ Γ Tx).bind fun Tx' => ?_
        cases Tx' with
        | pushout A B C f g =>
            refine (checkTyWf_le hle S Φ (.snoc Γ (.pushout A B C f g)) M).bind fun _ => ?_
            refine (bidir_le hle S Φ (.snoc Γ A) fl (some (M.tsubstFast .inlPSub))).bind fun _ => ?_
            refine (bidir_le hle S Φ (.snoc Γ B) fr (some (M.tsubstFast .inrPSub))).bind fun _ => ?_
            refine (bidir_le hle S Φ.dshiftFast (.snoc Γ.dshiftFast C.dshiftFast) fg
              (some (M.dshiftFast.tsubstFast (.gluePSub f g)))).bind fun _ => ?_
            refine (convTm_le hle S Φ (.snoc Γ C) (fg.dsubst1Fast .zero)
              (fl.tsubstFast (.appVarSub f))
              ((M.tsubstFast .inlPSub).tsubstFast (.appVarSub f))).bind fun ok0 => ?_
            split
            · exact .refl _
            · refine (convTm_le hle S Φ (.snoc Γ C) (fg.dsubst1Fast .one)
                (fr.tsubstFast (.appVarSub g))
                ((M.tsubstFast .inrPSub).tsubstFast (.appVarSub g))).bind fun ok1 => ?_
              split
              · exact .refl _
              · exact finish_le hle S Φ Γ expected (M.tsubst1Fast x)
        | _ => dsimp only; exact .refl _
    | .coePushout A B C f g r r' b, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (checkTyWf_le hle S Φ.dshiftFast Γ.dshiftFast A).bind fun _ => ?_
        refine (checkTyWf_le hle S Φ.dshiftFast Γ.dshiftFast B).bind fun _ => ?_
        refine (checkTyWf_le hle S Φ.dshiftFast Γ.dshiftFast C).bind fun _ => ?_
        refine (bidir_le hle S Φ.dshiftFast Γ.dshiftFast f (some (.pi C A.tshiftFast))).bind fun _ => ?_
        refine (bidir_le hle S Φ.dshiftFast Γ.dshiftFast g (some (.pi C B.tshiftFast))).bind fun _ => ?_
        refine (bidir_le hle S Φ Γ b
          (some (.pushout (A.dsubst1Fast r) (B.dsubst1Fast r) (C.dsubst1Fast r)
            (f.dsubst1Fast r) (g.dsubst1Fast r)))).bind fun _ => ?_
        exact finish_le hle S Φ Γ expected
          (.pushout (A.dsubst1Fast r') (B.dsubst1Fast r') (C.dsubst1Fast r')
            (f.dsubst1Fast r') (g.dsubst1Fast r'))
    | .coeHit (.leaf _) _ _ _, _ | .coeHit (.unOp .list _) _ _ _, _ | .coeHit (.sum _ _) _ _ _, _
    | .coeHit (.binder _ _ _) _ _ _, _ | .coeHit (.pathP _ _ _) _ _ _, _ | .coeHit (.el _) _ _ _, _
    | .coeHit (.glue _ _ _ _) _ _ _, _ =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]
        dsimp only [bidirStep, withExpected]; exact .refl _
    | .cPushout a b c f g, expected =>
        rw [bidir_unfold (cmp := w₁), bidir_unfold (cmp := w₂)]; dsimp only [bidirStep]
        refine (bidir_le hle S Φ Γ a none).bind fun Ta => ?_
        refine (whnfTy_le hle S Φ Γ Ta).bind fun Ta' => ?_
        split
        · next l1 =>
            refine (bidir_le hle S Φ Γ b none).bind fun Tb => ?_
            refine (whnfTy_le hle S Φ Γ Tb).bind fun Tb' => ?_
            split
            · next l2 =>
                refine (bidir_le hle S Φ Γ c none).bind fun Tc => ?_
                refine (whnfTy_le hle S Φ Γ Tc).bind fun Tc' => ?_
                split
                · next l3 =>
                    refine (bidir_le hle S Φ Γ f (some (.pi (.el c) (Ty.el a).tshiftFast))).bind fun _ => ?_
                    refine (bidir_le hle S Φ Γ g (some (.pi (.el c) (Ty.el b).tshiftFast))).bind fun _ => ?_
                    exact finish_le hle S Φ Γ expected (.u (.lmax l1 (.lmax l2 l3)))
                · exact .refl _
            · exact .refl _
        · exact .refl _
end

theorem inferType_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (inferType (cmp := w₁) f₁ S Φ Γ t) (inferType (cmp := w₂) f₂ S Φ Γ t) :=
  bidir_le hle S Φ Γ t none

theorem checkType_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) (A : Ty d n) :
    OutcomeLe (checkType (cmp := w₁) f₁ S Φ Γ t A) (checkType (cmp := w₂) f₂ S Φ Γ t A) :=
  (bidir_le hle S Φ Γ t (some A)).map _

theorem checkDeclWith_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) (d : Decl) :
    OutcomeLe (checkDeclWith (cmp := w₁) f₁ S d) (checkDeclWith (cmp := w₂) f₂ S d) := by
  simp only [checkDeclWith]
  refine .ite (.refl _) ?_
  refine (checkTyWf_le hle S [] .nil d.ty).bind fun _ => ?_
  cases d.kind with
  | defDecl body => exact checkType_le hle S [] .nil body d.ty
  | opaqueDecl body => exact checkType_le hle S [] .nil body d.ty
  | axiomDecl => exact .refl _

variable [cmp : GlueCmp]

theorem finish_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (expected : Option (Ty d n)) (inferred : Ty d n) :
    OutcomeLe (finish f₁ S Φ Γ expected inferred) (finish f₂ S Φ Γ expected inferred) :=
  finish_le hle S Φ Γ expected inferred

theorem checkTyWf_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    OutcomeLe (checkTyWf f₁ S Φ Γ A) (checkTyWf f₂ S Φ Γ A) :=
  checkTyWf_le hle S Φ Γ A

theorem bidir_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) (expected : Option (Ty d n)) :
    OutcomeLe (bidir f₁ S Φ Γ t expected) (bidir f₂ S Φ Γ t expected) :=
  bidir_le hle S Φ Γ t expected

theorem inferType_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (inferType f₁ S Φ Γ t) (inferType f₂ S Φ Γ t) :=
  inferType_le hle S Φ Γ t

theorem checkType_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) (A : Ty d n) :
    OutcomeLe (checkType f₁ S Φ Γ t A) (checkType f₂ S Φ Γ t A) :=
  checkType_le hle S Φ Γ t A

theorem checkDeclWith_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) (d : Decl) :
    OutcomeLe (checkDeclWith f₁ S d) (checkDeclWith f₂ S d) :=
  checkDeclWith_le hle S d

theorem checkTyWf_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (h : checkTyWf f₁ S Φ Γ A = .ok ()) : checkTyWf f₂ S Φ Γ A = .ok () :=
  (checkTyWf_mono hle S Φ Γ A).ok_eq h

theorem bidir_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {expected : Option (Ty d n)} {T : Ty d n}
    (h : bidir f₁ S Φ Γ t expected = .ok T) : bidir f₂ S Φ Γ t expected = .ok T :=
  (bidir_mono hle S Φ Γ t expected).ok_eq h

theorem inferType_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {T : Ty d n}
    (h : inferType f₁ S Φ Γ t = .ok T) : inferType f₂ S Φ Γ t = .ok T :=
  (inferType_mono hle S Φ Γ t).ok_eq h

theorem checkType_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (h : checkType f₁ S Φ Γ t A = .ok ()) : checkType f₂ S Φ Γ t A = .ok () :=
  (checkType_mono hle S Φ Γ t A).ok_eq h

theorem checkDeclWith_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d : Decl}
    (h : checkDeclWith f₁ S d = .ok ()) : checkDeclWith f₂ S d = .ok () :=
  (checkDeclWith_mono hle S d).ok_eq h

end Algorithms

theorem OutcomeLe.orElse {o₁ o₂ : CheckOutcome Unit} {p₁ p₂ : Unit → CheckOutcome Unit}
    (ho : OutcomeLe o₁ o₂) (hp : OutcomeLe (p₁ ()) (p₂ ())) :
    OutcomeLe (o₁.orElse p₁) (o₂.orElse p₂) := by
  cases o₁ with
  | ok _ => rw [ho.ok_eq rfl]; exact .refl _
  | error e => rw [ho.error_eq rfl]; exact hp
  | outOfFuel s =>
      simp only [CheckOutcome.orElse]
      split
      · next h₁ =>
        have h₂ := hp.ok_eq h₁
        cases o₂ <;> simp only [h₂, OutcomeLe]
      · trivial

theorem checkDecl_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) (d : Decl) :
    OutcomeLe (checkDecl f₁ S d) (checkDecl f₂ S d) :=
  .orElse (checkDeclWith_mono (cmp := _) hle S d) (checkDeclWith_mono (cmp := _) hle S d)

theorem checkSigAux_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) :
    ∀ (acc : Sig) (ds : List Decl),
      OutcomeLe (checkSigAux f₁ acc ds) (checkSigAux f₂ acc ds)
  | _, [] => .refl _
  | acc, d :: ds =>
      (checkDecl_mono hle acc d).bind fun _ => checkSigAux_mono hle (acc.snoc d) ds

theorem checkSig_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) :
    OutcomeLe (checkSig f₁ S) (checkSig f₂ S) :=
  checkSigAux_mono hle .nil S.decls.toList

theorem checkDecl_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d : Decl}
    (h : checkDecl f₁ S d = .ok ()) : checkDecl f₂ S d = .ok () :=
  (checkDecl_mono hle S d).ok_eq h

theorem checkSig_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig}
    (h : checkSig f₁ S = .ok ()) : checkSig f₂ S = .ok () :=
  (checkSig_mono hle S).ok_eq h

section Algorithms

variable [cmp : GlueCmp]

/-! ## 2. Fuel-Free Algorithmic Predicates (`WhnfTyOk`, `ConvTyOk`, `ConvTmOk`) -/

/-- Fuel-free algorithmic weak-head type normalization: holds when `whnfTy` succeeds
    at some finite fuel budget. -/
def WhnfTyOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A A' : Ty d n) : Prop :=
  ∃ fuel, whnfTy fuel S Φ Γ A = .ok A'

/-- Fuel-free algorithmic type conversion: holds when `convTy` accepts at some finite fuel. -/
def ConvTyOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : Prop :=
  ∃ fuel, convTy fuel S Φ Γ A B = .ok true

/-- Fuel-free algorithmic term conversion: holds when `convTm` accepts at some finite fuel. -/
def ConvTmOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : Prop :=
  ∃ fuel, convTm fuel S Φ Γ t u A = .ok true

theorem convTyOk_refl (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    ConvTyOk S Φ Γ A A :=
  ⟨1, convTy_refl 0 S Φ Γ A⟩

theorem convTmOk_refl (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) (A : Ty d n) :
    ConvTmOk S Φ Γ t t A :=
  ⟨1, convTm_refl 0 S Φ Γ t A⟩

theorem whnfTyOk_sum (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    WhnfTyOk S Φ Γ (.sum A B) (.sum A B) := ⟨1, rfl⟩

theorem whnfTyOk_pi (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) (B : Ty d (n + 1)) :
    WhnfTyOk S Φ Γ (.pi A B) (.pi A B) := ⟨1, rfl⟩

theorem whnfTyOk_sigma (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) (B : Ty d (n + 1)) :
    WhnfTyOk S Φ Γ (.sigma A B) (.sigma A B) := ⟨1, rfl⟩

theorem whnfTyOk_pathP (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty (d + 1) n) (a0 a1 : Tm d n) :
    WhnfTyOk S Φ Γ (.pathP A a0 a1) (.pathP A a0 a1) := ⟨1, rfl⟩

theorem whnfTyOk_u (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (l : Lvl) :
    WhnfTyOk S Φ Γ (.u l) (.u l) := ⟨1, rfl⟩

theorem whnfTyOk_list (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    WhnfTyOk S Φ Γ (.list A) (.list A) := ⟨1, rfl⟩

theorem whnfTyOk_susp (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    WhnfTyOk S Φ Γ (.susp A) (.susp A) := ⟨1, rfl⟩

theorem whnfTyOk_trunc (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    WhnfTyOk S Φ Γ (.trunc A) (.trunc A) := ⟨1, rfl⟩

theorem whnfTyOk_id (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) (a0 a1 : Tm d n) :
    WhnfTyOk S Φ Γ (.id A a0 a1) (.id A a0 a1) := ⟨1, rfl⟩

theorem whnfTyOk_quot (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) (R : Ty d (n + 2)) :
    WhnfTyOk S Φ Γ (.quot A R) (.quot A R) := ⟨1, rfl⟩

theorem whnfTyOk_pushout (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A B C : Ty d n) (f g : Tm d n) :
    WhnfTyOk S Φ Γ (.pushout A B C f g) (.pushout A B C f g) := ⟨1, rfl⟩

/-- Terms whose checking branch in `bidir` coincides with synthesis followed by `convTy`
    (all `F1`–`F6b` forms except checking-only introductions and domain-annotated `lam`). -/
def usesSynthSwitch {d n : Nat} : Tm d n → Bool
  | .inl _ | .inr _ | .lam _ _ | .pair _ _ | .plam _
  | .abort | .split _ _ _ _ | .nil | .cons _ _
  | .north | .south | .merid _ _
  | .inTrunc _ | .squash _ _ _ | .idIn _ _
  | .quotIn _ | .quotEq _ _ _ _ | .quotTrunc _ _ _ _ _ _
  | .inlP _ | .inrP _ | .glueP _ _ _ _ => false
  | _ => true

private theorem finish_none_to_some {f₁ f₂ : Nat} {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {inferred E : Ty d n}
    (hc : convTy f₂ S Φ Γ inferred E = .ok true) :
    finish (max f₁ f₂) S Φ Γ (some E) inferred = .ok E := by
  simp only [finish, CheckOutcome.bind, convTy_mono_ok (Nat.le_max_right f₁ f₂) hc, ite_true]

/-- Switching lemma: any term with `usesSynthSwitch = true` that synthesizes `A` at fuel `f₁`
    checks against any `convTy`-convertible expected type `E` at fuel `max f₁ f₂`. -/
theorem bidir_synth_to_check {f₁ f₂ : Nat} {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A E : Ty d n}
    (hsw : usesSynthSwitch t = true)
    (hs : bidir f₁ S Φ Γ t none = .ok A)
    (hc : convTy f₂ S Φ Γ A E = .ok true) :
    bidir (max f₁ f₂) S Φ Γ t (some E) = .ok E := by
  have h1 : f₁ ≤ max f₁ f₂ := Nat.le_max_left f₁ f₂
  have hfin : finish (max f₁ f₂) S Φ Γ (some E) A = .ok E := finish_none_to_some hc
  match t with
  | .inl _ | .inr _ | .lam _ _ | .pair _ _ | .plam _ | .abort | .split _ _ _ _ | .nil | .cons _ _
  | .north | .south | .merid _ _ | .inTrunc _ | .squash _ _ _ | .idIn _ _
  | .quotIn _ | .quotEq _ _ _ _ | .quotTrunc _ _ _ _ _ _
  | .inlP _ | .inrP _ | .glueP _ _ _ _ =>
      cases hsw
  | .var x =>
      rw [bidir_unfold] at hs ⊢; simp only [bidirStep, finish] at hs ⊢
      cases hs; exact hfin
  | .const c ls =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      cases hlu : S.lookup c with
      | none => rw [hlu] at hs; cases hs
      | some decl =>
          rw [hlu] at hs
          dsimp only at hs
          split at hs
          · next hlen =>
              simp only [hlen, ↓reduceIte]
              simp only [finish] at hs; cases hs; exact hfin
          · cases hs
  | .emptyRec C t =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hC, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, ht, h3⟩ := CheckOutcome.bind_ok h2
      simp only [finish] at h3; cases h3
      simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hC, bidir_mono_ok h1 ht, hfin]
  | .tt | .true | .false | .zero | .natLit _ | .base | .loop _ | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cS1 _ =>
      rw [bidir_unfold] at hs ⊢; simp only [bidirStep, finish] at hs ⊢
      cases hs; exact hfin
  | .boolRec C t u0 u1 =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hC, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, ht, h3⟩ := CheckOutcome.bind_ok h2
      obtain ⟨_, hu0, h4⟩ := CheckOutcome.bind_ok h3
      obtain ⟨_, hu1, h5⟩ := CheckOutcome.bind_ok h4
      simp only [finish] at h5; cases h5
      simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hC, bidir_mono_ok h1 ht,
        bidir_mono_ok h1 hu0, bidir_mono_ok h1 hu1, hfin]
  | .succ t =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, ht, h2⟩ := CheckOutcome.bind_ok hs
      simp only [finish] at h2; cases h2
      simp only [CheckOutcome.bind, bidir_mono_ok h1 ht, hfin]
  | .natRec C z s t =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hC, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, hz, h3⟩ := CheckOutcome.bind_ok h2
      obtain ⟨_, hs', h4⟩ := CheckOutcome.bind_ok h3
      obtain ⟨_, ht, h5⟩ := CheckOutcome.bind_ok h4
      simp only [finish] at h5; cases h5
      simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hC, bidir_mono_ok h1 hz,
        bidir_mono_ok h1 hs', bidir_mono_ok h1 ht, hfin]
  | .sumRec C u v t =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Tt, ht, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Tt', hwh, h3⟩ := CheckOutcome.bind_ok h2
      cases Tt' with
      | sum A0 B0 =>
          obtain ⟨_, hC, h4⟩ := CheckOutcome.bind_ok h3
          obtain ⟨_, hu, h5⟩ := CheckOutcome.bind_ok h4
          obtain ⟨_, hv, h6⟩ := CheckOutcome.bind_ok h5
          simp only [finish] at h6; cases h6
          simp only [CheckOutcome.bind, bidir_mono_ok h1 ht, whnfTy_mono_ok h1 hwh,
            checkTyWf_mono_ok h1 hC, bidir_mono_ok h1 hu, bidir_mono_ok h1 hv, hfin]
      | _ => cases h3
  | .app f u =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Tf, hf, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Tf', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · obtain ⟨_, hu, h4⟩ := CheckOutcome.bind_ok h3
        simp only [finish] at h4; cases h4
        simp only [CheckOutcome.bind, bidir_mono_ok h1 hf, whnfTy_mono_ok h1 hwh,
          bidir_mono_ok h1 hu, hfin]
      · cases h3
  | .fst p =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Tp, hp, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Tp', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · simp only [finish] at h3; cases h3
        simp only [CheckOutcome.bind, bidir_mono_ok h1 hp, whnfTy_mono_ok h1 hwh, hfin]
      · cases h3
  | .snd p =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Tp, hp, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Tp', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · simp only [finish] at h3; cases h3
        simp only [CheckOutcome.bind, bidir_mono_ok h1 hp, whnfTy_mono_ok h1 hwh, hfin]
      · cases h3
  | .papp p r =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Tp, hp, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Tp', hwh, h3⟩ := CheckOutcome.bind_ok h2
      cases Tp' with
      | pathP A0 _ _ =>
          simp only [finish] at h3; cases h3
          simp only [CheckOutcome.bind, bidir_mono_ok h1 hp, whnfTy_mono_ok h1 hwh, hfin]
      | _ => cases h3
  | .com A0 r r' φ u b =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hA, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, hu, h3⟩ := CheckOutcome.bind_ok h2
      obtain ⟨_, hb, h4⟩ := CheckOutcome.bind_ok h3
      obtain ⟨ok, hok, h5⟩ := CheckOutcome.bind_ok h4
      cases ok with
      | false => cases h5
      | true =>
          simp only [finish] at h5; cases h5
          simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hA, bidir_mono_ok h1 hu,
            bidir_mono_ok h1 hb, convTm_mono_ok h1 hok, ite_true, hfin]
  | .fhcom A0 r r' φ u b =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      split at hs
      · next hdisc =>
          simp only [hdisc, ite_true]
          obtain ⟨_, hA, h2⟩ := CheckOutcome.bind_ok hs
          obtain ⟨_, hu, h3⟩ := CheckOutcome.bind_ok h2
          obtain ⟨_, hb, h4⟩ := CheckOutcome.bind_ok h3
          obtain ⟨ok, hok, h5⟩ := CheckOutcome.bind_ok h4
          cases ok with
          | false => cases h5
          | true =>
              simp only [finish] at h5; cases h5
              simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hA, bidir_mono_ok h1 hu,
                bidir_mono_ok h1 hb, convTm_mono_ok h1 hok, ite_true, hfin]
      · cases hs
  | .ann t0 A0 =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hA, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, ht, h3⟩ := CheckOutcome.bind_ok h2
      simp only [finish] at h3; cases h3
      simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hA, bidir_mono_ok h1 ht, hfin]
  | .cU l j =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      split at hs
      · next hlt =>
          simp only [hlt, ite_true]
          simp only [finish] at hs; cases hs; exact hfin
      · cases hs
  | .cSum a b =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Ta, ha, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · obtain ⟨Tb, hb, h4⟩ := CheckOutcome.bind_ok h3
        obtain ⟨Tb', hwhb, h5⟩ := CheckOutcome.bind_ok h4
        split at h5
        · simp only [finish] at h5; cases h5
          simp only [CheckOutcome.bind, bidir_mono_ok h1 ha, whnfTy_mono_ok h1 hwh,
            bidir_mono_ok h1 hb, whnfTy_mono_ok h1 hwhb, hfin]
        · cases h5
      · cases h3
  | .cPi a b =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Ta, ha, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · obtain ⟨Tb, hb, h4⟩ := CheckOutcome.bind_ok h3
        obtain ⟨Tb', hwhb, h5⟩ := CheckOutcome.bind_ok h4
        split at h5
        · simp only [finish] at h5; cases h5
          simp only [CheckOutcome.bind, bidir_mono_ok h1 ha, whnfTy_mono_ok h1 hwh,
            bidir_mono_ok h1 hb, whnfTy_mono_ok h1 hwhb, hfin]
        · cases h5
      · cases h3
  | .cSigma a b =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Ta, ha, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · obtain ⟨Tb, hb, h4⟩ := CheckOutcome.bind_ok h3
        obtain ⟨Tb', hwhb, h5⟩ := CheckOutcome.bind_ok h4
        split at h5
        · simp only [finish] at h5; cases h5
          simp only [CheckOutcome.bind, bidir_mono_ok h1 ha, whnfTy_mono_ok h1 hwh,
            bidir_mono_ok h1 hb, whnfTy_mono_ok h1 hwhb, hfin]
        · cases h5
      · cases h3
  | .cPathP a a0 a1 =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Ta, ha, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · obtain ⟨_, ha0, h4⟩ := CheckOutcome.bind_ok h3
        obtain ⟨_, ha1, h5⟩ := CheckOutcome.bind_ok h4
        simp only [finish] at h5; cases h5
        simp only [CheckOutcome.bind, bidir_mono_ok h1 ha, whnfTy_mono_ok h1 hwh,
          bidir_mono_ok h1 ha0, bidir_mono_ok h1 ha1, hfin]
      · cases h3
  | .cGlue φ u e b =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Tb, hb, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Tb', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · next l =>
          obtain ⟨_, hu, h4⟩ := CheckOutcome.bind_ok h3
          obtain ⟨_, he, h5⟩ := CheckOutcome.bind_ok h4
          simp only [finish] at h5; cases h5
          have hu' := (mapMismatchToLevel_mono (bidir_mono h1 S (φ :: Φ) Γ u (some (.u l)))).ok_eq hu
          simp only [CheckOutcome.bind, bidir_mono_ok h1 hb, whnfTy_mono_ok h1 hwh, hu',
            bidir_mono_ok h1 he, hfin]
      · cases h3
  | .lift a =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Ta, ha, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · simp only [finish] at h3; cases h3
        simp only [CheckOutcome.bind, bidir_mono_ok h1 ha, whnfTy_mono_ok h1 hwh, hfin]
      · cases h3
  | .glueTm φ U e B u a =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hU, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, hB, h3⟩ := CheckOutcome.bind_ok h2
      obtain ⟨_, he, h4⟩ := CheckOutcome.bind_ok h3
      obtain ⟨_, hu, h5⟩ := CheckOutcome.bind_ok h4
      obtain ⟨_, ha, h6⟩ := CheckOutcome.bind_ok h5
      obtain ⟨ok, hok, h7⟩ := CheckOutcome.bind_ok h6
      cases ok with
      | false => cases h7
      | true =>
          simp only [finish] at h7; cases h7
          simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hU, checkTyWf_mono_ok h1 hB,
            bidir_mono_ok h1 he, bidir_mono_ok h1 hu, bidir_mono_ok h1 ha,
            convTm_mono_ok h1 hok, ite_true, hfin]
  | .unglue φ e B g =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hB, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Tg, hg, h3⟩ := CheckOutcome.bind_ok h2
      obtain ⟨Tg', hwh, h4⟩ := CheckOutcome.bind_ok h3
      simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hB, bidir_mono_ok h1 hg, whnfTy_mono_ok h1 hwh]
      split at h4
      · next hent =>
          simp only [hent, ite_true]
          obtain ⟨_, he, h5⟩ := CheckOutcome.bind_ok h4
          simp only [finish] at h5; cases h5
          simp only [bidir_mono_ok h1 he, hfin]
      · next hnent =>
          simp only [hnent]
          cases Tg' with
          | glue φ' U' e' B' =>
              dsimp only at h4
              split at h4
              · next hceq =>
                  simp only [hceq, ite_true]
                  obtain ⟨okB, hokB, h5⟩ := CheckOutcome.bind_ok h4
                  cases okB with
                  | false => cases h5
                  | true =>
                      obtain ⟨_, he, h6⟩ := CheckOutcome.bind_ok h5
                      obtain ⟨okE, hokE, h7⟩ := CheckOutcome.bind_ok h6
                      cases okE with
                      | false => cases h7
                      | true =>
                          simp only [finish] at h7; cases h7
                          simp only [Bool.false_eq_true, ite_false, convTy_mono_ok h1 hokB, ite_true,
                            bidir_mono_ok h1 he, convTm_mono_ok h1 hokE, hfin]
              · cases h4
          | _ => cases h4
  | .listRec C z c xs =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Txs, hxs, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Txs', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · obtain ⟨_, hC, h4⟩ := CheckOutcome.bind_ok h3
        obtain ⟨_, hz, h5⟩ := CheckOutcome.bind_ok h4
        obtain ⟨_, hc', h6⟩ := CheckOutcome.bind_ok h5
        simp only [finish] at h6; cases h6
        simp only [CheckOutcome.bind, bidir_mono_ok h1 hxs, whnfTy_mono_ok h1 hwh,
          checkTyWf_mono_ok h1 hC, bidir_mono_ok h1 hz, bidir_mono_ok h1 hc', hfin]
      · cases h3
  | .cList a =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Ta, ha, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · simp only [finish] at h3; cases h3
        simp only [CheckOutcome.bind, bidir_mono_ok h1 ha, whnfTy_mono_ok h1 hwh, hfin]
      · cases h3
  | .s1Rec C b l x =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hC, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, hb, h3⟩ := CheckOutcome.bind_ok h2
      obtain ⟨_, hl, h4⟩ := CheckOutcome.bind_ok h3
      obtain ⟨ok0, hok0, h5⟩ := CheckOutcome.bind_ok h4
      cases ok0 with
      | false => cases h5
      | true =>
          obtain ⟨ok1, hok1, h6⟩ := CheckOutcome.bind_ok h5
          cases ok1 with
          | false => cases h6
          | true =>
              obtain ⟨_, hx, h7⟩ := CheckOutcome.bind_ok h6
              simp only [finish] at h7; cases h7
              simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hC, bidir_mono_ok h1 hb,
                bidir_mono_ok h1 hl, convTm_mono_ok h1 hok0, convTm_mono_ok h1 hok1,
                Bool.not_true, Bool.false_eq_true, ite_false, bidir_mono_ok h1 hx, hfin]
  | .suspRec C nTerm sTerm m x =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Tx, hx, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Tx', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · obtain ⟨_, hC, h4⟩ := CheckOutcome.bind_ok h3
        obtain ⟨_, hn, h5⟩ := CheckOutcome.bind_ok h4
        obtain ⟨_, hs', h6⟩ := CheckOutcome.bind_ok h5
        obtain ⟨_, hm, h7⟩ := CheckOutcome.bind_ok h6
        obtain ⟨ok0, hok0, h8⟩ := CheckOutcome.bind_ok h7
        cases ok0 with
        | false => cases h8
        | true =>
            obtain ⟨ok1, hok1, h9⟩ := CheckOutcome.bind_ok h8
            cases ok1 with
            | false => cases h9
            | true =>
                simp only [finish] at h9; cases h9
                simp only [CheckOutcome.bind, bidir_mono_ok h1 hx, whnfTy_mono_ok h1 hwh,
                  checkTyWf_mono_ok h1 hC, bidir_mono_ok h1 hn, bidir_mono_ok h1 hs',
                  bidir_mono_ok h1 hm, convTm_mono_ok h1 hok0, convTm_mono_ok h1 hok1,
                  Bool.not_true, Bool.false_eq_true, ite_false, hfin]
      · cases h3
  | .coeSusp A0 r r' b =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hA, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, hb, h3⟩ := CheckOutcome.bind_ok h2
      simp only [finish] at h3; cases h3
      simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hA, bidir_mono_ok h1 hb, hfin]
  | .cSusp a =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Ta, ha, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · simp only [finish] at h3; cases h3
        simp only [CheckOutcome.bind, bidir_mono_ok h1 ha, whnfTy_mono_ok h1 hwh, hfin]
      · cases h3
  | .truncRec C f sq x =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Tx, hx, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Tx', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · obtain ⟨_, hC, h4⟩ := CheckOutcome.bind_ok h3
        obtain ⟨_, hf, h5⟩ := CheckOutcome.bind_ok h4
        obtain ⟨_, hsq, h6⟩ := CheckOutcome.bind_ok h5
        simp only [finish] at h6; cases h6
        simp only [CheckOutcome.bind, bidir_mono_ok h1 hx, whnfTy_mono_ok h1 hwh,
          checkTyWf_mono_ok h1 hC, bidir_mono_ok h1 hf, bidir_mono_ok h1 hsq, hfin]
      · cases h3
  | .coeTrunc A0 r r' b =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hA, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, hb, h3⟩ := CheckOutcome.bind_ok h2
      simp only [finish] at h3; cases h3
      simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hA, bidir_mono_ok h1 hb, hfin]
  | .cTrunc a =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Ta, ha, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · simp only [finish] at h3; cases h3
        simp only [CheckOutcome.bind, bidir_mono_ok h1 ha, whnfTy_mono_ok h1 hwh, hfin]
      · cases h3
  | .idRec A0 a0 C dTerm e =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hA, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, h0, h3⟩ := CheckOutcome.bind_ok h2
      obtain ⟨_, hC, h4⟩ := CheckOutcome.bind_ok h3
      obtain ⟨_, hd, h5⟩ := CheckOutcome.bind_ok h4
      obtain ⟨Te, he, h6⟩ := CheckOutcome.bind_ok h5
      obtain ⟨Te', hwh, h7⟩ := CheckOutcome.bind_ok h6
      cases Te' with
      | id A' a0' a1 =>
          obtain ⟨okA, hokA, h8⟩ := CheckOutcome.bind_ok h7
          cases okA with
          | false => cases h8
          | true =>
              obtain ⟨ok0, hok0, h9⟩ := CheckOutcome.bind_ok h8
              cases ok0 with
              | false => cases h9
              | true =>
                  simp only [finish] at h9; cases h9
                  simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hA, bidir_mono_ok h1 h0,
                    checkTyWf_mono_ok h1 hC, bidir_mono_ok h1 hd, bidir_mono_ok h1 he,
                    whnfTy_mono_ok h1 hwh, convTy_mono_ok h1 hokA, convTm_mono_ok h1 hok0,
                    Bool.not_true, Bool.false_eq_true, ite_false, hfin]
      | _ => cases h7
  | .coeId A0 a0 a1 r r' b =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hA, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, h0, h3⟩ := CheckOutcome.bind_ok h2
      obtain ⟨_, h1', h4⟩ := CheckOutcome.bind_ok h3
      obtain ⟨_, hb, h5⟩ := CheckOutcome.bind_ok h4
      simp only [finish] at h5; cases h5
      simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hA, bidir_mono_ok h1 h0,
        bidir_mono_ok h1 h1', bidir_mono_ok h1 hb, hfin]
  | .cId a a0 a1 =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Ta, ha, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · obtain ⟨_, ha0, h4⟩ := CheckOutcome.bind_ok h3
        obtain ⟨_, ha1, h5⟩ := CheckOutcome.bind_ok h4
        simp only [finish] at h5; cases h5
        simp only [CheckOutcome.bind, bidir_mono_ok h1 ha, whnfTy_mono_ok h1 hwh,
          bidir_mono_ok h1 ha0, bidir_mono_ok h1 ha1, hfin]
      · cases h3
  | .quotRec C f eq tr x =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Tx, hx, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Tx', hwh, h3⟩ := CheckOutcome.bind_ok h2
      cases Tx' with
      | quot A0 R0 =>
          obtain ⟨_, hC, h4⟩ := CheckOutcome.bind_ok h3
          obtain ⟨_, hf, h5⟩ := CheckOutcome.bind_ok h4
          obtain ⟨_, heq, h6⟩ := CheckOutcome.bind_ok h5
          obtain ⟨_, htr, h7⟩ := CheckOutcome.bind_ok h6
          simp only [finish] at h7; cases h7
          simp only [CheckOutcome.bind, bidir_mono_ok h1 hx, whnfTy_mono_ok h1 hwh,
            checkTyWf_mono_ok h1 hC, bidir_mono_ok h1 hf, bidir_mono_ok h1 heq,
            bidir_mono_ok h1 htr, hfin]
      | _ => cases h3
  | .coeQuot A0 R0 r r' b =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hA, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, hR, h3⟩ := CheckOutcome.bind_ok h2
      obtain ⟨_, hb, h4⟩ := CheckOutcome.bind_ok h3
      simp only [finish] at h4; cases h4
      simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hA, checkTyWf_mono_ok h1 hR,
        bidir_mono_ok h1 hb, hfin]
  | .cQuot a r =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Ta, ha, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · obtain ⟨Tr, hr, h4⟩ := CheckOutcome.bind_ok h3
        obtain ⟨Tr', hwhr, h5⟩ := CheckOutcome.bind_ok h4
        split at h5
        · simp only [finish] at h5; cases h5
          simp only [CheckOutcome.bind, bidir_mono_ok h1 ha, whnfTy_mono_ok h1 hwh,
            bidir_mono_ok h1 hr, whnfTy_mono_ok h1 hwhr, hfin]
        · cases h5
      · cases h3
  | .pushoutRec M fl fr fg x =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Tx, hx, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Tx', hwh, h3⟩ := CheckOutcome.bind_ok h2
      cases Tx' with
      | pushout A0 B0 C0 f0 g0 =>
          obtain ⟨_, hM, h4⟩ := CheckOutcome.bind_ok h3
          obtain ⟨_, hfl, h5⟩ := CheckOutcome.bind_ok h4
          obtain ⟨_, hfr, h6⟩ := CheckOutcome.bind_ok h5
          obtain ⟨_, hfg, h7⟩ := CheckOutcome.bind_ok h6
          obtain ⟨ok0, hok0, h8⟩ := CheckOutcome.bind_ok h7
          cases ok0 with
          | false => cases h8
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h8
              obtain ⟨ok1, hok1, h9⟩ := CheckOutcome.bind_ok h8
              cases ok1 with
              | false => cases h9
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h9
                  simp only [finish] at h9; cases h9
                  simp only [CheckOutcome.bind, bidir_mono_ok h1 hx, whnfTy_mono_ok h1 hwh,
                    checkTyWf_mono_ok h1 hM, bidir_mono_ok h1 hfl, bidir_mono_ok h1 hfr,
                    bidir_mono_ok h1 hfg, convTm_mono_ok h1 hok0, convTm_mono_ok h1 hok1,
                    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfin]
      | _ => cases h3
  | .coePushout A0 B0 C0 f0 g0 r r' b =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨_, hA, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨_, hB, h3⟩ := CheckOutcome.bind_ok h2
      obtain ⟨_, hC, h4⟩ := CheckOutcome.bind_ok h3
      obtain ⟨_, hf, h5⟩ := CheckOutcome.bind_ok h4
      obtain ⟨_, hg, h6⟩ := CheckOutcome.bind_ok h5
      obtain ⟨_, hb, h7⟩ := CheckOutcome.bind_ok h6
      simp only [finish] at h7; cases h7
      simp only [CheckOutcome.bind, checkTyWf_mono_ok h1 hA, checkTyWf_mono_ok h1 hB,
        checkTyWf_mono_ok h1 hC, bidir_mono_ok h1 hf, bidir_mono_ok h1 hg,
        bidir_mono_ok h1 hb, hfin]
  | .coeHit (.leaf _) _ _ _ | .coeHit (.unOp .list _) _ _ _ | .coeHit (.sum _ _) _ _ _
  | .coeHit (.binder _ _ _) _ _ _ | .coeHit (.pathP _ _ _) _ _ _ | .coeHit (.el _) _ _ _
  | .coeHit (.glue _ _ _ _) _ _ _ =>
      rw [bidir_unfold] at hs; dsimp only [bidirStep] at hs; cases hs
  | .cPushout a b c f g =>
      rw [bidir_unfold] at hs ⊢; dsimp only [bidirStep] at hs ⊢
      obtain ⟨Ta, ha, h2⟩ := CheckOutcome.bind_ok hs
      obtain ⟨Ta', hwhA, h3⟩ := CheckOutcome.bind_ok h2
      split at h3
      · obtain ⟨Tb, hb, h4⟩ := CheckOutcome.bind_ok h3
        obtain ⟨Tb', hwhB, h5⟩ := CheckOutcome.bind_ok h4
        split at h5
        · obtain ⟨Tc, hc0, h6⟩ := CheckOutcome.bind_ok h5
          obtain ⟨Tc', hwhC, h7⟩ := CheckOutcome.bind_ok h6
          split at h7
          · obtain ⟨_, hf, h8⟩ := CheckOutcome.bind_ok h7
            obtain ⟨_, hg, h9⟩ := CheckOutcome.bind_ok h8
            simp only [finish] at h9; cases h9
            simp only [CheckOutcome.bind, bidir_mono_ok h1 ha, whnfTy_mono_ok h1 hwhA,
              bidir_mono_ok h1 hb, whnfTy_mono_ok h1 hwhB,
              bidir_mono_ok h1 hc0, whnfTy_mono_ok h1 hwhC,
              bidir_mono_ok h1 hf, bidir_mono_ok h1 hg, hfin]
          · cases h7
        · cases h5
      · cases h3

/-! ## 3. Fuel-Free Bidirectional Typing Specification (`BidirTyWf`, `BidirSynth`, `BidirCheck`) -/

mutual
  /-- Fuel-free bidirectional type well-formedness across all `F1`–`F4` type formers. -/
  inductive BidirTyWf (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Prop where
    | empty {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : BidirTyWf S Φ Γ .empty
    | unit {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : BidirTyWf S Φ Γ .unit
    | bool {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : BidirTyWf S Φ Γ .bool
    | nat {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : BidirTyWf S Φ Γ .nat
    | sum {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
        BidirTyWf S Φ Γ A → BidirTyWf S Φ Γ B → BidirTyWf S Φ Γ (.sum A B)
    | pi {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
        BidirTyWf S Φ Γ A → BidirTyWf S Φ (.snoc Γ A) B → BidirTyWf S Φ Γ (.pi A B)
    | sigma {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
        BidirTyWf S Φ Γ A → BidirTyWf S Φ (.snoc Γ A) B → BidirTyWf S Φ Γ (.sigma A B)
    | pathP {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
        BidirTyWf S Φ.dshift Γ.dshift A →
        BidirCheck S Φ Γ a0 (A.dsubst1 .zero) →
        BidirCheck S Φ Γ a1 (A.dsubst1 .one) →
        BidirTyWf S Φ Γ (.pathP A a0 a1)
    | u {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : BidirTyWf S Φ Γ (.u l)
    | el {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {Ta : Ty d n} {l : Lvl} :
        BidirSynth S Φ Γ a Ta →
        WhnfTyOk S Φ Γ Ta (.u l) →
        BidirTyWf S Φ Γ (.el a)
    | glue {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {φ : Cof d} {T B : Ty d n} {e : Tm d n} :
        BidirTyWf S (φ :: Φ) Γ T →
        BidirTyWf S Φ Γ B →
        BidirCheck S (φ :: Φ) Γ e (equivTy T B) →
        BidirTyWf S Φ Γ (.glue φ T e B)
    | list {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        BidirTyWf S Φ Γ A → BidirTyWf S Φ Γ (.list A)
    | s1 {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : BidirTyWf S Φ Γ .s1
    | susp {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        BidirTyWf S Φ Γ A → BidirTyWf S Φ Γ (.susp A)
    | trunc {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        BidirTyWf S Φ Γ A → BidirTyWf S Φ Γ (.trunc A)
    | id {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {a0 a1 : Tm d n} :
        BidirTyWf S Φ Γ A →
        BidirCheck S Φ Γ a0 A →
        BidirCheck S Φ Γ a1 A →
        BidirTyWf S Φ Γ (.id A a0 a1)
    | quot {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)} :
        BidirTyWf S Φ Γ A →
        BidirTyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        BidirTyWf S Φ Γ (.quot A R)
    | pushout {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g : Tm d n} :
        BidirTyWf S Φ Γ A →
        BidirTyWf S Φ Γ B →
        BidirTyWf S Φ Γ C →
        BidirCheck S Φ Γ f (.pi C A.tshift) →
        BidirCheck S Φ Γ g (.pi C B.tshift) →
        BidirTyWf S Φ Γ (.pushout A B C f g)

  /-- Fuel-free bidirectional type synthesis (`t ⇒ A`) across all `F1`–`F4` synthesizing forms. -/
  inductive BidirSynth (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Ty d n → Prop where
    | var {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (x : Fin n) :
        BidirSynth S Φ Γ (.var x) (Γ.lookup x)
    | const {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {ls : List Lvl} {decl : Decl} :
        S.lookup c = some decl →
        ls.length = decl.levelParams →
        BidirSynth S Φ Γ (.const c ls) (decl.ty.lsubst ls).closedShift
    | emptyRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {t : Tm d n} :
        BidirTyWf S Φ (.snoc Γ .empty) C →
        BidirCheck S Φ Γ t .empty →
        BidirSynth S Φ Γ (.emptyRec C t) (C.tsubst1 t)
    | tt {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : BidirSynth S Φ Γ .tt .unit
    | true {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : BidirSynth S Φ Γ .true .bool
    | false {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : BidirSynth S Φ Γ .false .bool
    | boolRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {t u0 u1 : Tm d n} :
        BidirTyWf S Φ (.snoc Γ .bool) C →
        BidirCheck S Φ Γ t .bool →
        BidirCheck S Φ Γ u0 (C.tsubst1 .true) →
        BidirCheck S Φ Γ u1 (C.tsubst1 .false) →
        BidirSynth S Φ Γ (.boolRec C t u0 u1) (C.tsubst1 t)
    | zero {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : BidirSynth S Φ Γ .zero .nat
    | natLit {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (k : Nat) : BidirSynth S Φ Γ (.natLit k) .nat
    | succ {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} :
        BidirCheck S Φ Γ t .nat →
        BidirSynth S Φ Γ (.succ t) .nat
    | natRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {z t : Tm d n} {s : Tm d (n + 2)} :
        BidirTyWf S Φ (.snoc Γ .nat) C →
        BidirCheck S Φ Γ z (C.tsubst1 .zero) →
        BidirCheck S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        BidirCheck S Φ Γ t .nat →
        BidirSynth S Φ Γ (.natRec C z s t) (C.tsubst1 t)
    | sumRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {u v : Tm d (n + 1)} {t : Tm d n} {Tt A B : Ty d n} :
        BidirSynth S Φ Γ t Tt →
        WhnfTyOk S Φ Γ Tt (.sum A B) →
        BidirTyWf S Φ (.snoc Γ (.sum A B)) C →
        BidirCheck S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        BidirCheck S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        BidirSynth S Φ Γ (.sumRec C u v t) (C.tsubst1 t)
    | lam {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {t : Tm d (n + 1)} {B : Ty d (n + 1)} :
        BidirTyWf S Φ Γ A →
        BidirSynth S Φ (.snoc Γ A) t B →
        BidirSynth S Φ Γ (.lam A t) (.pi A B)
    | app {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {f u : Tm d n} {Tf A : Ty d n} {B : Ty d (n + 1)} :
        BidirSynth S Φ Γ f Tf →
        WhnfTyOk S Φ Γ Tf (.pi A B) →
        BidirCheck S Φ Γ u A →
        BidirSynth S Φ Γ (.app f u) (B.tsubst1 u)
    | fst {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {p : Tm d n} {Tp A : Ty d n} {B : Ty d (n + 1)} :
        BidirSynth S Φ Γ p Tp →
        WhnfTyOk S Φ Γ Tp (.sigma A B) →
        BidirSynth S Φ Γ (.fst p) A
    | snd {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {p : Tm d n} {Tp A : Ty d n} {B : Ty d (n + 1)} :
        BidirSynth S Φ Γ p Tp →
        WhnfTyOk S Φ Γ Tp (.sigma A B) →
        BidirSynth S Φ Γ (.snd p) (B.tsubst1 (.fst p))
    | papp {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {p : Tm d n} {r : Dim d}
        {Tp : Ty d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
        BidirSynth S Φ Γ p Tp →
        WhnfTyOk S Φ Γ Tp (.pathP A a0 a1) →
        BidirSynth S Φ Γ (.papp p r) (A.dsubst1 r)
    | com {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d}
        {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        BidirTyWf S Φ.dshift Γ.dshift A →
        BidirCheck S (φ.dshift :: Φ.dshift) Γ.dshift t A →
        BidirCheck S Φ Γ b (A.dsubst1 r) →
        ConvTmOk S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r) →
        BidirSynth S Φ Γ (.com A r r' φ t b) (A.dsubst1 r')
    | fhcom {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {r r' : Dim d}
        {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        A.hasFhcom = true →
        BidirTyWf S Φ Γ A →
        BidirCheck S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        BidirCheck S Φ Γ b A →
        ConvTmOk S (φ :: Φ) Γ (t.dsubst1 r) b A →
        BidirSynth S Φ Γ (.fhcom A r r' φ t b) A
    | ann {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        BidirTyWf S Φ Γ A →
        BidirCheck S Φ Γ t A →
        BidirSynth S Φ Γ (.ann t A) A
    | cEmpty {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : BidirSynth S Φ Γ (.cEmpty l) (.u l)
    | cUnit {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : BidirSynth S Φ Γ (.cUnit l) (.u l)
    | cBool {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : BidirSynth S Φ Γ (.cBool l) (.u l)
    | cNat {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : BidirSynth S Φ Γ (.cNat l) (.u l)
    | cU {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {l j : Lvl} :
        Lvl.Lt j l → BidirSynth S Φ Γ (.cU l j) (.u l)
    | cSum {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a b : Tm d n} {Ta Tb : Ty d n} {l1 l2 : Lvl} :
        BidirSynth S Φ Γ a Ta →
        WhnfTyOk S Φ Γ Ta (.u l1) →
        BidirSynth S Φ Γ b Tb →
        WhnfTyOk S Φ Γ Tb (.u l2) →
        BidirSynth S Φ Γ (.cSum a b) (.u (.lmax l1 l2))
    | cPi {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {b : Tm d (n + 1)}
        {Ta : Ty d n} {Tb : Ty d (n + 1)} {l1 l2 : Lvl} :
        BidirSynth S Φ Γ a Ta →
        WhnfTyOk S Φ Γ Ta (.u l1) →
        BidirSynth S Φ (.snoc Γ (.el a)) b Tb →
        WhnfTyOk S Φ (.snoc Γ (.el a)) Tb (.u l2) →
        BidirSynth S Φ Γ (.cPi a b) (.u (.lmax l1 l2))
    | cSigma {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {b : Tm d (n + 1)}
        {Ta : Ty d n} {Tb : Ty d (n + 1)} {l1 l2 : Lvl} :
        BidirSynth S Φ Γ a Ta →
        WhnfTyOk S Φ Γ Ta (.u l1) →
        BidirSynth S Φ (.snoc Γ (.el a)) b Tb →
        WhnfTyOk S Φ (.snoc Γ (.el a)) Tb (.u l2) →
        BidirSynth S Φ Γ (.cSigma a b) (.u (.lmax l1 l2))
    | cPathP {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm (d + 1) n} {a0 a1 : Tm d n}
        {Ta : Ty (d + 1) n} {l : Lvl} :
        BidirSynth S Φ.dshift Γ.dshift a Ta →
        WhnfTyOk S Φ.dshift Γ.dshift Ta (.u l) →
        BidirCheck S Φ Γ a0 (.el (a.dsubst1 .zero)) →
        BidirCheck S Φ Γ a1 (.el (a.dsubst1 .one)) →
        BidirSynth S Φ Γ (.cPathP a a0 a1) (.u l)
    | cGlue {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {φ : Cof d} {t e b : Tm d n}
        {Tb : Ty d n} {l : Lvl} :
        BidirSynth S Φ Γ b Tb →
        WhnfTyOk S Φ Γ Tb (.u l) →
        BidirCheck S (φ :: Φ) Γ t (.u l) →
        BidirCheck S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) →
        BidirSynth S Φ Γ (.cGlue φ t e b) (.u l)
    | lift {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {Ta : Ty d n} {l : Lvl} :
        BidirSynth S Φ Γ a Ta →
        WhnfTyOk S Φ Γ Ta (.u l) →
        BidirSynth S Φ Γ (.lift a) (.u (.succ l))
    | glueTm {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {φ : Cof d} {U B : Ty d n} {e t a : Tm d n} :
        BidirTyWf S (φ :: Φ) Γ U →
        BidirTyWf S Φ Γ B →
        BidirCheck S (φ :: Φ) Γ e (equivTy U B) →
        BidirCheck S (φ :: Φ) Γ t U →
        BidirCheck S Φ Γ a B →
        ConvTmOk S (φ :: Φ) Γ (.app (.fst e) t) a B →
        BidirSynth S Φ Γ (.glueTm φ U e B t a) (.glue φ U e B)
    | unglue_true {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {φ : Cof d} {e g : Tm d n}
        {B Tg Tg' : Ty d n} :
        BidirTyWf S Φ Γ B →
        BidirSynth S Φ Γ g Tg →
        WhnfTyOk S Φ Γ Tg Tg' →
        CofEntails Φ φ →
        BidirCheck S (φ :: Φ) Γ e (equivTy Tg' B) →
        BidirSynth S Φ Γ (.unglue φ e B g) B
    | unglue_glue {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {φ φ' : Cof d} {e e' g : Tm d n}
        {B Tg U' B' : Ty d n} :
        BidirTyWf S Φ Γ B →
        BidirSynth S Φ Γ g Tg →
        WhnfTyOk S Φ Γ Tg (.glue φ' U' e' B') →
        ¬ CofEntails Φ φ →
        CofEq Φ φ' φ →
        ConvTyOk S Φ Γ B' B →
        BidirCheck S (φ :: Φ) Γ e (equivTy U' B) →
        ConvTmOk S (φ' :: Φ) Γ e' e (equivTy U' B') →
        BidirSynth S Φ Γ (.unglue φ e B g) B
    | listRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {z xs : Tm d n} {c : Tm d (n + 3)} {Txs A : Ty d n} :
        BidirSynth S Φ Γ xs Txs →
        WhnfTyOk S Φ Γ Txs (.list A) →
        BidirTyWf S Φ (.snoc Γ (.list A)) C →
        BidirCheck S Φ Γ z (C.tsubst1 .nil) →
        BidirCheck S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
          c (C.tsubst TSub.listStep) →
        BidirSynth S Φ Γ (.listRec C z c xs) (C.tsubst1 xs)
    | cList {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {Ta : Ty d n} {l : Lvl} :
        BidirSynth S Φ Γ a Ta →
        WhnfTyOk S Φ Γ Ta (.u l) →
        BidirSynth S Φ Γ (.cList a) (.u l)
    | base {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : BidirSynth S Φ Γ .base .s1
    | loop {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (r : Dim d) : BidirSynth S Φ Γ (.loop r) .s1
    | s1Rec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {b x : Tm d n} {l : Tm (d + 1) n} :
        BidirTyWf S Φ (.snoc Γ .s1) C →
        BidirCheck S Φ Γ b (C.tsubst1 .base) →
        BidirCheck S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))) →
        ConvTmOk S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base) →
        ConvTmOk S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base) →
        BidirCheck S Φ Γ x .s1 →
        BidirSynth S Φ Γ (.s1Rec C b l x) (C.tsubst1 x)
    | cS1 {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : BidirSynth S Φ Γ (.cS1 l) (.u l)
    | suspRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {nTerm sTerm x : Tm d n} {m : Tm (d + 1) (n + 1)} {Tx A : Ty d n} :
        BidirSynth S Φ Γ x Tx →
        WhnfTyOk S Φ Γ Tx (.susp A) →
        BidirTyWf S Φ (.snoc Γ (.susp A)) C →
        BidirCheck S Φ Γ nTerm (C.tsubst1 .north) →
        BidirCheck S Φ Γ sTerm (C.tsubst1 .south) →
        BidirCheck S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid) →
        ConvTmOk S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift →
        ConvTmOk S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift →
        BidirSynth S Φ Γ (.suspRec C nTerm sTerm m x) (C.tsubst1 x)
    | coeSusp {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        BidirTyWf S Φ.dshift Γ.dshift A →
        BidirCheck S Φ Γ b (.susp (A.dsubst1 r)) →
        BidirSynth S Φ Γ (.coeSusp A r r' b) (.susp (A.dsubst1 r'))
    | cSusp {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {Ta : Ty d n} {l : Lvl} :
        BidirSynth S Φ Γ a Ta →
        WhnfTyOk S Φ Γ Ta (.u l) →
        BidirSynth S Φ Γ (.cSusp a) (.u l)
    | truncRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {f : Tm d (n + 1)} {sq x : Tm d n} {Tx A : Ty d n} :
        BidirSynth S Φ Γ x Tx →
        WhnfTyOk S Φ Γ Tx (.trunc A) →
        BidirTyWf S Φ (.snoc Γ (.trunc A)) C →
        BidirCheck S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub) →
        BidirCheck S Φ Γ sq (truncSqTy A C) →
        BidirSynth S Φ Γ (.truncRec C f sq x) (C.tsubst1 x)
    | coeTrunc {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        BidirTyWf S Φ.dshift Γ.dshift A →
        BidirCheck S Φ Γ b (.trunc (A.dsubst1 r)) →
        BidirSynth S Φ Γ (.coeTrunc A r r' b) (.trunc (A.dsubst1 r'))
    | cTrunc {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {Ta : Ty d n} {l : Lvl} :
        BidirSynth S Φ Γ a Ta →
        WhnfTyOk S Φ Γ Ta (.u l) →
        BidirSynth S Φ Γ (.cTrunc a) (.u l)
    | idRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A A' Te : Ty d n} {a0 a0' a1 dTerm e : Tm d n} {C : Ty d (n + 2)} :
        BidirTyWf S Φ Γ A →
        BidirCheck S Φ Γ a0 A →
        BidirTyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C →
        BidirCheck S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)) →
        BidirSynth S Φ Γ e Te →
        WhnfTyOk S Φ Γ Te (.id A' a0' a1) →
        ConvTyOk S Φ Γ A A' →
        ConvTmOk S Φ Γ a0 a0' A →
        BidirSynth S Φ Γ (.idRec A a0 C dTerm e) (C.tsubst2 a1 e)
    | coeId {d n} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        BidirTyWf S Φ.dshift Γ.dshift A →
        BidirCheck S Φ.dshift Γ.dshift a0 A →
        BidirCheck S Φ.dshift Γ.dshift a1 A →
        BidirCheck S Φ Γ b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) →
        BidirSynth S Φ Γ (.coeId A a0 a1 r r' b) (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r'))
    | cId {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a a0 a1 : Tm d n} {Ta : Ty d n} {l : Lvl} :
        BidirSynth S Φ Γ a Ta →
        WhnfTyOk S Φ Γ Ta (.u l) →
        BidirCheck S Φ Γ a0 (.el a) →
        BidirCheck S Φ Γ a1 (.el a) →
        BidirSynth S Φ Γ (.cId a a0 a1) (.u l)
    | quotRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {f : Tm d (n + 1)} {eq tr x : Tm d n} {Tx A : Ty d n} {R : Ty d (n + 2)} :
        BidirSynth S Φ Γ x Tx →
        WhnfTyOk S Φ Γ Tx (.quot A R) →
        BidirTyWf S Φ (.snoc Γ (.quot A R)) C →
        BidirCheck S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub) →
        BidirCheck S Φ Γ eq (quotEqTy A R C f) →
        BidirCheck S Φ Γ tr (quotSetTy A R C) →
        BidirSynth S Φ Γ (.quotRec C f eq tr x) (C.tsubst1 x)
    | coeQuot {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)}
        {r r' : Dim d} {b : Tm d n} :
        BidirTyWf S Φ.dshift Γ.dshift A →
        BidirTyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R →
        BidirCheck S Φ Γ b (.quot (A.dsubst1 r) (R.dsubst1 r)) →
        BidirSynth S Φ Γ (.coeQuot A R r r' b) (.quot (A.dsubst1 r') (R.dsubst1 r'))
    | cQuot {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {r : Tm d (n + 2)}
        {Ta : Ty d n} {Tr : Ty d (n + 2)} {l1 l2 : Lvl} :
        BidirSynth S Φ Γ a Ta →
        WhnfTyOk S Φ Γ Ta (.u l1) →
        BidirSynth S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) r Tr →
        WhnfTyOk S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) Tr (.u l2) →
        BidirSynth S Φ Γ (.cQuot a r) (.u (.lmax l1 l2))
    | pushoutRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {M : Ty d (n + 1)}
        {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)} {x : Tm d n}
        {Tx A B C : Ty d n} {f g : Tm d n} :
        BidirSynth S Φ Γ x Tx →
        WhnfTyOk S Φ Γ Tx (.pushout A B C f g) →
        BidirTyWf S Φ (.snoc Γ (.pushout A B C f g)) M →
        BidirCheck S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub) →
        BidirCheck S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub) →
        BidirCheck S Φ.dshift (.snoc Γ.dshift C.dshift) fg
          (M.dshift.tsubst (TSub.gluePSub f g)) →
        ConvTmOk S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
          ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) →
        ConvTmOk S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
          ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) →
        BidirSynth S Φ Γ (.pushoutRec M fl fr fg x) (M.tsubst1 x)
    | coePushout {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty (d + 1) n}
        {f g : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        BidirTyWf S Φ.dshift Γ.dshift A →
        BidirTyWf S Φ.dshift Γ.dshift B →
        BidirTyWf S Φ.dshift Γ.dshift C →
        BidirCheck S Φ.dshift Γ.dshift f (.pi C A.tshift) →
        BidirCheck S Φ.dshift Γ.dshift g (.pi C B.tshift) →
        BidirCheck S Φ Γ b
          (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) →
        BidirSynth S Φ Γ (.coePushout A B C f g r r' b)
          (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r'))
    | cPushout {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a b c f g : Tm d n}
        {Ta Tb Tc : Ty d n} {l1 l2 l3 : Lvl} :
        BidirSynth S Φ Γ a Ta →
        WhnfTyOk S Φ Γ Ta (.u l1) →
        BidirSynth S Φ Γ b Tb →
        WhnfTyOk S Φ Γ Tb (.u l2) →
        BidirSynth S Φ Γ c Tc →
        WhnfTyOk S Φ Γ Tc (.u l3) →
        BidirCheck S Φ Γ f (.pi (.el c) (Ty.el a).tshift) →
        BidirCheck S Φ Γ g (.pi (.el c) (Ty.el b).tshift) →
        BidirSynth S Φ Γ (.cPushout a b c f g) (.u (.lmax l1 (.lmax l2 l3)))

  /-- Fuel-free bidirectional type checking (`t ⇐ E`) across all `F1`–`F4` forms. -/
  inductive BidirCheck (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Ty d n → Prop where
    | inl {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {E A B : Ty d n} :
        WhnfTyOk S Φ Γ E (.sum A B) →
        BidirCheck S Φ Γ t A →
        BidirCheck S Φ Γ (.inl t) E
    | inr {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {u : Tm d n} {E A B : Ty d n} :
        WhnfTyOk S Φ Γ E (.sum A B) →
        BidirCheck S Φ Γ u B →
        BidirCheck S Φ Γ (.inr u) E
    | lam {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' E : Ty d n} {B' : Ty d (n + 1)} {t : Tm d (n + 1)} :
        WhnfTyOk S Φ Γ E (.pi A' B') →
        BidirTyWf S Φ Γ A →
        ConvTyOk S Φ Γ A A' →
        BidirCheck S Φ (.snoc Γ A) t B' →
        BidirCheck S Φ Γ (.lam A t) E
    | pair {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {E A : Ty d n} {B : Ty d (n + 1)} :
        WhnfTyOk S Φ Γ E (.sigma A B) →
        BidirCheck S Φ Γ t A →
        BidirCheck S Φ Γ u (B.tsubst1 t) →
        BidirCheck S Φ Γ (.pair t u) E
    | plam {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm (d + 1) n}
        {E : Ty d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
        WhnfTyOk S Φ Γ E (.pathP A a0 a1) →
        BidirCheck S Φ.dshift Γ.dshift t A →
        ConvTmOk S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) →
        ConvTmOk S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) →
        BidirCheck S Φ Γ (.plam t) E
    | abort {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {E : Ty d n} :
        CofEntails Φ .cbot →
        BidirCheck S Φ Γ .abort E
    | split {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {t u : Tm d n} {E : Ty d n} :
        CofEntails Φ (.cor φ ψ) →
        BidirCheck S (φ :: Φ) Γ t E →
        BidirCheck S (ψ :: Φ) Γ u E →
        ConvTmOk S (φ :: ψ :: Φ) Γ t u E →
        BidirCheck S Φ Γ (.split φ t ψ u) E
    | nil {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {E A : Ty d n} :
        WhnfTyOk S Φ Γ E (.list A) →
        BidirCheck S Φ Γ .nil E
    | cons {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {hd tl : Tm d n} {E A : Ty d n} :
        WhnfTyOk S Φ Γ E (.list A) →
        BidirCheck S Φ Γ hd A →
        BidirCheck S Φ Γ tl (.list A) →
        BidirCheck S Φ Γ (.cons hd tl) E
    | north {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {E A : Ty d n} :
        WhnfTyOk S Φ Γ E (.susp A) →
        BidirCheck S Φ Γ .north E
    | south {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {E A : Ty d n} :
        WhnfTyOk S Φ Γ E (.susp A) →
        BidirCheck S Φ Γ .south E
    | merid {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} (r : Dim d) {E A : Ty d n} :
        WhnfTyOk S Φ Γ E (.susp A) →
        BidirCheck S Φ Γ a A →
        BidirCheck S Φ Γ (.merid a r) E
    | inTrunc {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {E A : Ty d n} :
        WhnfTyOk S Φ Γ E (.trunc A) →
        BidirCheck S Φ Γ a A →
        BidirCheck S Φ Γ (.inTrunc a) E
    | squash {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {x y : Tm d n} (r : Dim d) {E A : Ty d n} :
        WhnfTyOk S Φ Γ E (.trunc A) →
        BidirCheck S Φ Γ x (.trunc A) →
        BidirCheck S Φ Γ y (.trunc A) →
        BidirCheck S Φ Γ (.squash x y r) E
    | idIn {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {φ : Cof d} {p : Tm d n}
        {E A : Ty d n} {a0 a1 : Tm d n} :
        WhnfTyOk S Φ Γ E (.id A a0 a1) →
        BidirCheck S Φ Γ p (.pathP A.dshift a0 a1) →
        ConvTmOk S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a0.dshift A.dshift →
        BidirCheck S Φ Γ (.idIn φ p) E
    | quotIn {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {E A : Ty d n} {R : Ty d (n + 2)} :
        WhnfTyOk S Φ Γ E (.quot A R) →
        BidirCheck S Φ Γ a A →
        BidirCheck S Φ Γ (.quotIn a) E
    | quotEq {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a0 a1 rel : Tm d n} (r : Dim d)
        {E A : Ty d n} {R : Ty d (n + 2)} :
        WhnfTyOk S Φ Γ E (.quot A R) →
        BidirCheck S Φ Γ a0 A →
        BidirCheck S Φ Γ a1 A →
        BidirCheck S Φ Γ rel (R.tsubst2 a0 a1) →
        BidirCheck S Φ Γ (.quotEq a0 a1 rel r) E
    | quotTrunc {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {x y p q : Tm d n} (r s : Dim d)
        {E A : Ty d n} {R : Ty d (n + 2)} :
        WhnfTyOk S Φ Γ E (.quot A R) →
        BidirCheck S Φ Γ x (.quot A R) →
        BidirCheck S Φ Γ y (.quot A R) →
        BidirCheck S Φ Γ p (.pathP (Ty.quot A R).dshift x y) →
        BidirCheck S Φ Γ q (.pathP (Ty.quot A R).dshift x y) →
        BidirCheck S Φ Γ (.quotTrunc x y p q r s) E
    | inlP {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n}
        {E A B C : Ty d n} {f g : Tm d n} :
        WhnfTyOk S Φ Γ E (.pushout A B C f g) →
        BidirCheck S Φ Γ a A →
        BidirCheck S Φ Γ (.inlP a) E
    | inrP {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {b : Tm d n}
        {E A B C : Ty d n} {f g : Tm d n} :
        WhnfTyOk S Φ Γ E (.pushout A B C f g) →
        BidirCheck S Φ Γ b B →
        BidirCheck S Φ Γ (.inrP b) E
    | glueP {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {f g c : Tm d n} (r : Dim d)
        {E A B C : Ty d n} {fE gE : Tm d n} :
        WhnfTyOk S Φ Γ E (.pushout A B C fE gE) →
        BidirCheck S Φ Γ f (.pi C A.tshift) →
        BidirCheck S Φ Γ g (.pi C B.tshift) →
        BidirCheck S Φ Γ c C →
        ConvTmOk S Φ Γ f fE (.pi C A.tshift) →
        ConvTmOk S Φ Γ g gE (.pi C B.tshift) →
        BidirCheck S Φ Γ (.glueP f g c r) E
    | ofSynth {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A E : Ty d n} :
        usesSynthSwitch t = true →
        BidirSynth S Φ Γ t A →
        ConvTyOk S Φ Γ A E →
        BidirCheck S Φ Γ t E
end

end Algorithms

/-- Fuel-free bidirectional declaration well-formedness. A derivation may compare the annotations of `unglue` and
    `glueTm` in either way, but in the same way throughout the declaration. -/
inductive BidirDecl (S : Sig) : Decl → Prop where
  | defDecl [GlueCmp] {ty : Ty 0 0} {body : Tm 0 0} {u : Nat} :
      ty.lvlScoped u = true →
      body.lvlScoped u = true →
      BidirTyWf S [] .nil ty →
      BidirCheck S [] .nil body ty →
      BidirDecl S ⟨ty, .defDecl body, u⟩
  | opaqueDecl [GlueCmp] {ty : Ty 0 0} {body : Tm 0 0} {u : Nat} :
      ty.lvlScoped u = true →
      body.lvlScoped u = true →
      BidirTyWf S [] .nil ty →
      BidirCheck S [] .nil body ty →
      BidirDecl S ⟨ty, .opaqueDecl body, u⟩
  | axiomDecl [GlueCmp] {ty : Ty 0 0} {u : Nat} :
      ty.lvlScoped u = true →
      BidirTyWf S [] .nil ty →
      BidirDecl S ⟨ty, .axiomDecl, u⟩

/-- Fuel-free bidirectional signature well-formedness. -/
inductive BidirSig : Sig → Prop where
  | nil : BidirSig .nil
  | snoc {S : Sig} {d : Decl} : BidirSig S → BidirDecl S d → BidirSig (S.snoc d)

/-! ## 4. Completeness & Soundness of `Bidir*` -/

private theorem entailsDec_of_cofEntails {d : Nat} {Φ : FaceCtx d} {φ : Cof d}
    (h : CofEntails Φ φ) : entailsDec d Φ φ = true :=
  entailsDec_complete Φ φ h

private theorem entailsDec_false_of_not_cofEntails {d : Nat} {Φ : FaceCtx d} {φ : Cof d}
    (h : ¬ CofEntails Φ φ) : entailsDec d Φ φ = false := by
  cases he : entailsDec d Φ φ
  · rfl
  · exact False.elim (h (entailsDec_sound Φ φ he))

private theorem cofEqDec_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ ψ : Cof d}
    (h : CofEq Φ φ ψ) : cofEqDec d Φ φ ψ = true := by
  simp only [Feijoa.Rules.cofEqDec_def, Bool.and_eq_true]
  exact ⟨entailsDec_of_cofEntails h.1, entailsDec_of_cofEntails h.2⟩

section Algorithms

variable [cmp : GlueCmp]

mutual
  private theorem bidirTyWf_complete {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n},
        BidirTyWf S Φ Γ A → ∃ fuel, checkTyWf fuel S Φ Γ A = .ok ()
    | _, _, _, _, _, .empty | _, _, _, _, _, .unit | _, _, _, _, _, .bool | _, _, _, _, _, .nat | _, _, _, _, _, .u _ | _, _, _, _, _, .s1 => by exact ⟨0, rfl⟩
    | _, _, _, _, _, .sum hA hB => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirTyWf_complete hB
        refine ⟨max f1 f2, ?_⟩
        rw [checkTyWf_unfold]; simp only [checkTyWfStep, CheckOutcome.bind,
          checkTyWf_mono_ok (Nat.le_max_left f1 f2) hf1,
          checkTyWf_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, .pi hA hB => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirTyWf_complete hB
        refine ⟨max f1 f2, ?_⟩
        rw [checkTyWf_unfold]; simp only [checkTyWfStep, CheckOutcome.bind,
          checkTyWf_mono_ok (Nat.le_max_left f1 f2) hf1,
          checkTyWf_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, .sigma hA hB => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirTyWf_complete hB
        refine ⟨max f1 f2, ?_⟩
        rw [checkTyWf_unfold]; simp only [checkTyWfStep, CheckOutcome.bind,
          checkTyWf_mono_ok (Nat.le_max_left f1 f2) hf1,
          checkTyWf_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, .pathP hA h0 h1 => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirCheck_complete h0
        obtain ⟨f3, hf3⟩ := bidirCheck_complete h1
        let f := max f1 (max f2 f3)
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_max_left _ _
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [checkTyWf_unfold]; simp only [checkTyWfStep, FaceCtx.dshiftFast_eq, CheckOutcome.bind, CheckOutcome.map,
          Ctx.dshiftFast_eq, Ty.dsubst1Fast_eq,
          checkTyWf_mono_ok hle1 hf1, bidir_mono_ok hle2 hf2, bidir_mono_ok hle3 hf3]
    | _, _, _, _, _, .el ha hwh => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwh
        refine ⟨max f1 f2, ?_⟩
        rw [checkTyWf_unfold]; simp only [checkTyWfStep, CheckOutcome.bind,
          bidir_mono_ok (Nat.le_max_left f1 f2) hf1,
          whnfTy_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, .glue hT hB he => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hT
        obtain ⟨f2, hf2⟩ := bidirTyWf_complete hB
        obtain ⟨f3, hf3⟩ := bidirCheck_complete he
        let f := max f1 (max f2 f3)
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_max_left _ _
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [checkTyWf_unfold]; simp only [checkTyWfStep, equivTyFast_eq, CheckOutcome.bind, CheckOutcome.map,
          checkTyWf_mono_ok hle1 hf1, checkTyWf_mono_ok hle2 hf2, bidir_mono_ok hle3 hf3]
    | _, _, _, _, _, .list hA => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        exact ⟨f1, by rw [checkTyWf_unfold]; exact hf1⟩
    | _, _, _, _, _, .susp hA => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        exact ⟨f1, by rw [checkTyWf_unfold]; exact hf1⟩
    | _, _, _, _, _, .trunc hA => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        exact ⟨f1, by rw [checkTyWf_unfold]; exact hf1⟩
    | _, _, _, _, _, .id hA h0 h1 => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirCheck_complete h0
        obtain ⟨f3, hf3⟩ := bidirCheck_complete h1
        let f := max f1 (max f2 f3)
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_max_left _ _
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [checkTyWf_unfold]; simp only [checkTyWfStep, CheckOutcome.bind, CheckOutcome.map,
          checkTyWf_mono_ok hle1 hf1, bidir_mono_ok hle2 hf2, bidir_mono_ok hle3 hf3]
    | _, _, _, _, _, .quot hA hR => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirTyWf_complete hR
        refine ⟨max f1 f2, ?_⟩
        rw [checkTyWf_unfold]; simp only [checkTyWfStep, CheckOutcome.bind, Ty.tshiftFast_eq,
          checkTyWf_mono_ok (Nat.le_max_left f1 f2) hf1,
          checkTyWf_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, .pushout hA hB hC hf hg => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirTyWf_complete hB
        obtain ⟨f3, hf3⟩ := bidirTyWf_complete hC
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hf
        obtain ⟨f5, hf5⟩ := bidirCheck_complete hg
        let f := max (max f1 (max f2 f3)) (max f4 f5)
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := by omega
        have hle2 : f2 ≤ f := by omega
        have hle3 : f3 ≤ f := by omega
        have hle4 : f4 ≤ f := by omega
        have hle5 : f5 ≤ f := by omega
        rw [checkTyWf_unfold]; simp only [checkTyWfStep, CheckOutcome.bind, CheckOutcome.map,
          Ty.tshiftFast_eq,
          checkTyWf_mono_ok hle1 hf1, checkTyWf_mono_ok hle2 hf2, checkTyWf_mono_ok hle3 hf3,
          bidir_mono_ok hle4 hf4, bidir_mono_ok hle5 hf5]

  private theorem bidirSynth_complete {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        BidirSynth S Φ Γ t A → ∃ fuel, bidir fuel S Φ Γ t none = .ok A
    | _, _, _, _, _, _, .var _ => by exact ⟨0, by rw [bidir_unfold]; simp only [bidirStep, finish, Ctx.lookupFast_eq]⟩
    | _, _, _, _, _, _, .tt | _, _, _, _, _, _, .true
    | _, _, _, _, _, _, .false | _, _, _, _, _, _, .zero | _, _, _, _, _, _, .natLit _
    | _, _, _, _, _, _, .cEmpty _
    | _, _, _, _, _, _, .cUnit _ | _, _, _, _, _, _, .cBool _ | _, _, _, _, _, _, .cNat _
    | _, _, _, _, _, _, .base | _, _, _, _, _, _, .loop _ | _, _, _, _, _, _, .cS1 _ => by exact ⟨0, rfl⟩
    | _, _, _, _, _, _, .const hlu hlen => by exact ⟨0, by rw [bidir_unfold]; simp [bidirStep, hlu, hlen, finish, Ty.closedShiftFast_eq]⟩
    | _, _, _, _, _, _, .emptyRec hC ht => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hC
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ht
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind, Ty.tsubst1Fast_eq,
          checkTyWf_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .boolRec hC ht hu0 hu1 => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hC
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ht
        obtain ⟨f3, hf3⟩ := bidirCheck_complete hu0
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hu1
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind, Ty.tsubst1Fast_eq,
          checkTyWf_mono_ok h1 hf1, bidir_mono_ok h2 hf2,
          bidir_mono_ok h3 hf3, bidir_mono_ok h4 hf4]
    | _, _, _, _, _, _, .succ ht => by
        obtain ⟨f1, hf1⟩ := bidirCheck_complete ht
        refine ⟨f1, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind, hf1]
    | _, _, _, _, _, _, .natRec hC hz hs ht => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hC
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hz
        obtain ⟨f3, hf3⟩ := bidirCheck_complete hs
        obtain ⟨f4, hf4⟩ := bidirCheck_complete ht
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          Ty.tsubstFast_eq, FastTSub.toTSub,
          checkTyWf_mono_ok h1 hf1, bidir_mono_ok h2 hf2,
          bidir_mono_ok h3 hf3, bidir_mono_ok h4 hf4]
    | _, _, _, _, _, _, .sumRec ht hwh hC hu hv => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ht
        obtain ⟨f2, hf2⟩ := hwh
        obtain ⟨f3, hf3⟩ := bidirTyWf_complete hC
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hu
        obtain ⟨f5, hf5⟩ := bidirCheck_complete hv
        let f := max f1 (max (max f2 f3) (max f4 f5))
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_max_left _ _
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have h5 : f5 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          Ty.tsubstFast_eq, FastTSub.toTSub,
          bidir_mono_ok h1 hf1, whnfTy_mono_ok h2 hf2,
          checkTyWf_mono_ok h3 hf3, bidir_mono_ok h4 hf4, bidir_mono_ok h5 hf5]
    | _, _, _, _, _, _, .lam hA ht => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirSynth_complete ht
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, withLamExpected, CheckOutcome.bind, CheckOutcome.map,
          checkTyWf_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .app hf hwh hu => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete hf
        obtain ⟨f2, hf2⟩ := hwh
        obtain ⟨f3, hf3⟩ := bidirCheck_complete hu
        let f := max f1 (max f2 f3)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_max_left _ _
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind, Ty.tsubst1Fast_eq,
          bidir_mono_ok h1 hf1, whnfTy_mono_ok h2 hf2, bidir_mono_ok h3 hf3]
    | _, _, _, _, _, _, .fst hp hwh => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete hp
        obtain ⟨f2, hf2⟩ := hwh
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          bidir_mono_ok (Nat.le_max_left f1 f2) hf1,
          whnfTy_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .snd hp hwh => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete hp
        obtain ⟨f2, hf2⟩ := hwh
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind, Ty.tsubst1Fast_eq,
          bidir_mono_ok (Nat.le_max_left f1 f2) hf1,
          whnfTy_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .papp hp hwh => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete hp
        obtain ⟨f2, hf2⟩ := hwh
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind, Ty.dsubst1Fast_eq,
          bidir_mono_ok (Nat.le_max_left f1 f2) hf1,
          whnfTy_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .com hA ht hb hcap => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ht
        obtain ⟨f3, hf3⟩ := bidirCheck_complete hb
        obtain ⟨f4, hf4⟩ := hcap
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, Cof.dshiftFast_eq, finish, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Ty.dsubst1Fast_eq, Tm.dsubst1Fast_eq,
          checkTyWf_mono_ok h1 hf1, bidir_mono_ok h2 hf2,
          bidir_mono_ok h3 hf3, convTm_mono_ok h4 hf4, ite_true]
    | _, _, _, _, _, _, .fhcom hdisc hA ht hb hcap => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ht
        obtain ⟨f3, hf3⟩ := bidirCheck_complete hb
        obtain ⟨f4, hf4⟩ := hcap
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, Cof.dshiftFast_eq, hdisc, ite_true, finish, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Ty.dshiftFast_eq, Tm.dsubst1Fast_eq,
          checkTyWf_mono_ok h1 hf1, bidir_mono_ok h2 hf2,
          bidir_mono_ok h3 hf3, convTm_mono_ok h4 hf4]
    | _, _, _, _, _, _, .ann hA ht => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ht
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          checkTyWf_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .cU hlt => by exact ⟨0, by rw [bidir_unfold]; simp [bidirStep, (Lvl.ltDec_iff _ _).mpr hlt, finish]⟩
    | _, _, _, _, _, _, .cSum ha hwha hb hwhb => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwha
        obtain ⟨f3, hf3⟩ := bidirSynth_complete hb
        obtain ⟨f4, hf4⟩ := hwhb
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          bidir_mono_ok h1 hf1, whnfTy_mono_ok h2 hf2,
          bidir_mono_ok h3 hf3, whnfTy_mono_ok h4 hf4]
    | _, _, _, _, _, _, .cPi ha hwha hb hwhb => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwha
        obtain ⟨f3, hf3⟩ := bidirSynth_complete hb
        obtain ⟨f4, hf4⟩ := hwhb
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          bidir_mono_ok h1 hf1, whnfTy_mono_ok h2 hf2,
          bidir_mono_ok h3 hf3, whnfTy_mono_ok h4 hf4]
    | _, _, _, _, _, _, .cSigma ha hwha hb hwhb => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwha
        obtain ⟨f3, hf3⟩ := bidirSynth_complete hb
        obtain ⟨f4, hf4⟩ := hwhb
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          bidir_mono_ok h1 hf1, whnfTy_mono_ok h2 hf2,
          bidir_mono_ok h3 hf3, whnfTy_mono_ok h4 hf4]
    | _, _, _, _, _, _, .cPathP ha hwh ha0 ha1 => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwh
        obtain ⟨f3, hf3⟩ := bidirCheck_complete ha0
        obtain ⟨f4, hf4⟩ := bidirCheck_complete ha1
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, finish, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Tm.dsubst1Fast_eq,
          bidir_mono_ok h1 hf1, whnfTy_mono_ok h2 hf2,
          bidir_mono_ok h3 hf3, bidir_mono_ok h4 hf4]
    | _, _, _, _, _, _, .cGlue hb hwh ht he => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete hb
        obtain ⟨f2, hf2⟩ := hwh
        obtain ⟨f3, hf3⟩ := bidirCheck_complete ht
        obtain ⟨f4, hf4⟩ := bidirCheck_complete he
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, equivTyFast_eq, finish, CheckOutcome.bind, mapMismatchToLevel,
          bidir_mono_ok h1 hf1, whnfTy_mono_ok h2 hf2,
          bidir_mono_ok h3 hf3, bidir_mono_ok h4 hf4]
    | _, _, _, _, _, _, .lift ha hwh => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwh
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          bidir_mono_ok (Nat.le_max_left f1 f2) hf1,
          whnfTy_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .glueTm hU hB he ht ha hbdry => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hU
        obtain ⟨f2, hf2⟩ := bidirTyWf_complete hB
        obtain ⟨f3, hf3⟩ := bidirCheck_complete he
        obtain ⟨f4, hf4⟩ := bidirCheck_complete ht
        obtain ⟨f5, hf5⟩ := bidirCheck_complete ha
        obtain ⟨f6, hf6⟩ := hbdry
        let f := max (max f1 (max f2 f3)) (max f4 (max f5 f6))
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h5 : f5 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have h6 : f6 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        rw [bidir_unfold]; simp only [bidirStep, equivTyFast_eq, finish, CheckOutcome.bind,
          checkTyWf_mono_ok h1 hf1, checkTyWf_mono_ok h2 hf2,
          bidir_mono_ok h3 hf3, bidir_mono_ok h4 hf4,
          bidir_mono_ok h5 hf5, convTm_mono_ok h6 hf6, ite_true]
    | _, _, _, _, _, _, .unglue_true hB hg hwh hent he => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hB
        obtain ⟨f2, hf2⟩ := bidirSynth_complete hg
        obtain ⟨f3, hf3⟩ := hwh
        obtain ⟨f4, hf4⟩ := bidirCheck_complete he
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, equivTyFast_eq, finish, CheckOutcome.bind,
          checkTyWf_mono_ok h1 hf1, bidir_mono_ok h2 hf2, whnfTy_mono_ok h3 hf3,
          entailsDec_of_cofEntails hent, ite_true, bidir_mono_ok h4 hf4]
    | _, _, _, _, _, _, .unglue_glue hB hg hwh hnent hceq hokB he hokE => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hB
        obtain ⟨f2, hf2⟩ := bidirSynth_complete hg
        obtain ⟨f3, hf3⟩ := hwh
        obtain ⟨f4, hf4⟩ := hokB
        obtain ⟨f5, hf5⟩ := bidirCheck_complete he
        obtain ⟨f6, hf6⟩ := hokE
        let f := max (max f1 (max f2 f3)) (max f4 (max f5 f6))
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h5 : f5 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have h6 : f6 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        rw [bidir_unfold]; simp only [bidirStep, equivTyFast_eq, finish, CheckOutcome.bind,
          checkTyWf_mono_ok h1 hf1, bidir_mono_ok h2 hf2, whnfTy_mono_ok h3 hf3,
          entailsDec_false_of_not_cofEntails hnent, Bool.false_eq_true, ite_false,
          cofEqDec_of_cofEq hceq, ite_true,
          convTy_mono_ok h4 hf4, bidir_mono_ok h5 hf5, convTm_mono_ok h6 hf6]
    | _, _, _, _, _, _, .listRec hxs hwh hC hz hc => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete hxs
        obtain ⟨f2, hf2⟩ := hwh
        obtain ⟨f3, hf3⟩ := bidirTyWf_complete hC
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hz
        obtain ⟨f5, hf5⟩ := bidirCheck_complete hc
        let f := max f1 (max (max f2 f3) (max f4 f5))
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_max_left _ _
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have h5 : f5 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          Ty.tshiftFast_eq, Ty.listMotiveFast_eq, Ty.tsubstFast_eq, FastTSub.toTSub,
          bidir_mono_ok h1 hf1, whnfTy_mono_ok h2 hf2,
          checkTyWf_mono_ok h3 hf3, bidir_mono_ok h4 hf4, bidir_mono_ok h5 hf5]
    | _, _, _, _, _, _, .cList ha hwh => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwh
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          bidir_mono_ok (Nat.le_max_left f1 f2) hf1,
          whnfTy_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .s1Rec hC hb hl h0 h1 hx => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hC
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hb
        obtain ⟨f3, hf3⟩ := bidirCheck_complete hl
        obtain ⟨f4, hf4⟩ := h0
        obtain ⟨f5, hf5⟩ := h1
        obtain ⟨f6, hf6⟩ := bidirCheck_complete hx
        let f := max (max f1 (max f2 f3)) (max f4 (max f5 f6))
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have hle4 : f4 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hle5 : f5 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hle6 : f6 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, finish, CheckOutcome.bind,
          Ty.tsubst1Fast_eq, Ctx.dshiftFast_eq, Ty.dshiftFast_eq, Tm.dsubst1Fast_eq,
          checkTyWf_mono_ok hle1 hf1, bidir_mono_ok hle2 hf2, bidir_mono_ok hle3 hf3,
          convTm_mono_ok hle4 hf4, convTm_mono_ok hle5 hf5,
          Bool.not_true, Bool.false_eq_true, ite_false, bidir_mono_ok hle6 hf6]
    | _, _, _, _, _, _, .suspRec hx hwh hC hn hs hm h0 h1 => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete hx
        obtain ⟨f2, hf2⟩ := hwh
        obtain ⟨f3, hf3⟩ := bidirTyWf_complete hC
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hn
        obtain ⟨f5, hf5⟩ := bidirCheck_complete hs
        obtain ⟨f6, hf6⟩ := bidirCheck_complete hm
        obtain ⟨f7, hf7⟩ := h0
        obtain ⟨f8, hf8⟩ := h1
        let f := max (max (max f1 f2) (max f3 f4)) (max (max f5 f6) (max f7 f8))
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have hle4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have hle5 : f5 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have hle6 : f6 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have hle7 : f7 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hle8 : f8 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, finish, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Ty.dshiftFast_eq, Ty.tsubstFast_eq, FastTSub.toTSub,
          Tm.dsubst1Fast_eq, Tm.tshiftFast_eq, Ty.tshiftFast_eq,
          bidir_mono_ok hle1 hf1, whnfTy_mono_ok hle2 hf2,
          checkTyWf_mono_ok hle3 hf3, bidir_mono_ok hle4 hf4,
          bidir_mono_ok hle5 hf5, bidir_mono_ok hle6 hf6,
          convTm_mono_ok hle7 hf7, convTm_mono_ok hle8 hf8,
          Bool.not_true, Bool.false_eq_true, ite_false]
    | _, _, _, _, _, _, .coeSusp hA hb => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hb
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, finish, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Ty.dsubst1Fast_eq,
          checkTyWf_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .cSusp ha hwh => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwh
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          bidir_mono_ok (Nat.le_max_left f1 f2) hf1,
          whnfTy_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .truncRec hx hwh hC hf hsq => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete hx
        obtain ⟨f2, hf2⟩ := hwh
        obtain ⟨f3, hf3⟩ := bidirTyWf_complete hC
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hf
        obtain ⟨f5, hf5⟩ := bidirCheck_complete hsq
        let f := max (max f1 f2) (max f3 (max f4 f5))
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hle4 : f4 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hle5 : f5 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        rw [bidir_unfold]; simp only [bidirStep, truncSqTyFast_eq, finish, CheckOutcome.bind,
          Ty.tsubstFast_eq, FastTSub.toTSub,
          bidir_mono_ok hle1 hf1, whnfTy_mono_ok hle2 hf2,
          checkTyWf_mono_ok hle3 hf3, bidir_mono_ok hle4 hf4,
          bidir_mono_ok hle5 hf5]
    | _, _, _, _, _, _, .coeTrunc hA hb => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hb
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, finish, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Ty.dsubst1Fast_eq,
          checkTyWf_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .cTrunc ha hwh => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwh
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          bidir_mono_ok (Nat.le_max_left f1 f2) hf1,
          whnfTy_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .idRec hA h0 hC hd he hwh hokA hok0 => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirCheck_complete h0
        obtain ⟨f3, hf3⟩ := bidirTyWf_complete hC
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hd
        obtain ⟨f5, hf5⟩ := bidirSynth_complete he
        obtain ⟨f6, hf6⟩ := hwh
        obtain ⟨f7, hf7⟩ := hokA
        obtain ⟨f8, hf8⟩ := hok0
        let f := max (max (max f1 f2) (max f3 f4)) (max (max f5 f6) (max f7 f8))
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have hle4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have hle5 : f5 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have hle6 : f6 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have hle7 : f7 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hle8 : f8 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          Ty.tshiftFast_eq, Tm.tshiftFast_eq, Ty.tsubst2Fast_eq, Tm.reflIdFast_eq,
          checkTyWf_mono_ok hle1 hf1, bidir_mono_ok hle2 hf2,
          checkTyWf_mono_ok hle3 hf3, bidir_mono_ok hle4 hf4,
          bidir_mono_ok hle5 hf5, whnfTy_mono_ok hle6 hf6,
          convTy_mono_ok hle7 hf7, convTm_mono_ok hle8 hf8,
          Bool.not_true, Bool.false_eq_true, ite_false]
    | _, _, _, _, _, _, .coeId hA h0 h1 hb => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirCheck_complete h0
        obtain ⟨f3, hf3⟩ := bidirCheck_complete h1
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hb
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hle4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, finish, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Ty.dsubst1Fast_eq, Tm.dsubst1Fast_eq,
          checkTyWf_mono_ok hle1 hf1, bidir_mono_ok hle2 hf2,
          bidir_mono_ok hle3 hf3, bidir_mono_ok hle4 hf4]
    | _, _, _, _, _, _, .cId ha hwh h0 h1 => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwh
        obtain ⟨f3, hf3⟩ := bidirCheck_complete h0
        obtain ⟨f4, hf4⟩ := bidirCheck_complete h1
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hle4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          bidir_mono_ok hle1 hf1, whnfTy_mono_ok hle2 hf2,
          bidir_mono_ok hle3 hf3, bidir_mono_ok hle4 hf4]
    | _, _, _, _, _, _, .quotRec hx hwh hC hf heq htr => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete hx
        obtain ⟨f2, hf2⟩ := hwh
        obtain ⟨f3, hf3⟩ := bidirTyWf_complete hC
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hf
        obtain ⟨f5, hf5⟩ := bidirCheck_complete heq
        obtain ⟨f6, hf6⟩ := bidirCheck_complete htr
        let f := max (max f1 (max f2 f3)) (max f4 (max f5 f6))
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have hle4 : f4 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hle5 : f5 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hle6 : f6 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        rw [bidir_unfold]; simp only [bidirStep, quotEqTyFast_eq, quotSetTyFast_eq, finish, CheckOutcome.bind,
          Ty.tsubstFast_eq, FastTSub.toTSub,
          bidir_mono_ok hle1 hf1, whnfTy_mono_ok hle2 hf2,
          checkTyWf_mono_ok hle3 hf3, bidir_mono_ok hle4 hf4,
          bidir_mono_ok hle5 hf5, bidir_mono_ok hle6 hf6]
    | _, _, _, _, _, _, .coeQuot hA hR hb => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirTyWf_complete hR
        obtain ⟨f3, hf3⟩ := bidirCheck_complete hb
        let f := max f1 (max f2 f3)
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_max_left _ _
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, finish, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Ty.tshiftFast_eq, Ty.dsubst1Fast_eq,
          checkTyWf_mono_ok hle1 hf1, checkTyWf_mono_ok hle2 hf2,
          bidir_mono_ok hle3 hf3]
    | _, _, _, _, _, _, .cQuot ha hwh1 hr hwh2 => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwh1
        obtain ⟨f3, hf3⟩ := bidirSynth_complete hr
        obtain ⟨f4, hf4⟩ := hwh2
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hle4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          Ty.tshiftFast_eq,
          bidir_mono_ok hle1 hf1, whnfTy_mono_ok hle2 hf2,
          bidir_mono_ok hle3 hf3, whnfTy_mono_ok hle4 hf4]
    | _, _, _, _, _, _, .pushoutRec hx hwh hM hfl hfr hfg h0 h1 => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete hx
        obtain ⟨f2, hf2⟩ := hwh
        obtain ⟨f3, hf3⟩ := bidirTyWf_complete hM
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hfl
        obtain ⟨f5, hf5⟩ := bidirCheck_complete hfr
        obtain ⟨f6, hf6⟩ := bidirCheck_complete hfg
        obtain ⟨f7, hf7⟩ := h0
        obtain ⟨f8, hf8⟩ := h1
        let f := max (max (max f1 f2) (max f3 f4)) (max (max f5 f6) (max f7 f8))
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := by omega
        have hle2 : f2 ≤ f := by omega
        have hle3 : f3 ≤ f := by omega
        have hle4 : f4 ≤ f := by omega
        have hle5 : f5 ≤ f := by omega
        have hle6 : f6 ≤ f := by omega
        have hle7 : f7 ≤ f := by omega
        have hle8 : f8 ≤ f := by omega
        have hInl : ∀ {d n : Nat}, TSub.replace0 (.inlP (.var 0)) = TSub.inlPSub (d := d) (n := n) := rfl
        have hInr : ∀ {d n : Nat}, TSub.replace0 (.inrP (.var 0)) = TSub.inrPSub (d := d) (n := n) := rfl
        have hApp : ∀ {d n : Nat} (fn : Tm d n),
            TSub.replace0 (.app fn.tshift (.var 0)) = TSub.appVarSub fn := fun _ => rfl
        have hGlue : ∀ {d n : Nat} (f0 g0 : Tm d n),
            TSub.replace0 (.glueP f0.dshift.tshift g0.dshift.tshift (.var 0) (.var 0)) =
              TSub.gluePSub f0 g0 := fun _ _ => rfl
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, finish, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Ty.dshiftFast_eq, Ty.tsubstFast_eq,
          Tm.tsubstFast_eq, Tm.dsubst1Fast_eq, Tm.dshiftFast_eq, Tm.tshiftFast_eq,
          FastTSub.toTSub, hInl, hInr, hApp, hGlue,
          bidir_mono_ok hle1 hf1, whnfTy_mono_ok hle2 hf2,
          checkTyWf_mono_ok hle3 hf3, bidir_mono_ok hle4 hf4,
          bidir_mono_ok hle5 hf5, bidir_mono_ok hle6 hf6,
          convTm_mono_ok hle7 hf7, convTm_mono_ok hle8 hf8,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb => by
        obtain ⟨f1, hf1⟩ := bidirTyWf_complete hA
        obtain ⟨f2, hf2⟩ := bidirTyWf_complete hB
        obtain ⟨f3, hf3⟩ := bidirTyWf_complete hC
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hf
        obtain ⟨f5, hf5⟩ := bidirCheck_complete hg
        obtain ⟨f6, hf6⟩ := bidirCheck_complete hb
        let f := max (max f1 (max f2 f3)) (max f4 (max f5 f6))
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := by omega
        have hle2 : f2 ≤ f := by omega
        have hle3 : f3 ≤ f := by omega
        have hle4 : f4 ≤ f := by omega
        have hle5 : f5 ≤ f := by omega
        have hle6 : f6 ≤ f := by omega
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, finish, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Ty.tshiftFast_eq, Ty.dsubst1Fast_eq, Tm.dsubst1Fast_eq,
          checkTyWf_mono_ok hle1 hf1, checkTyWf_mono_ok hle2 hf2,
          checkTyWf_mono_ok hle3 hf3, bidir_mono_ok hle4 hf4,
          bidir_mono_ok hle5 hf5, bidir_mono_ok hle6 hf6]
    | _, _, _, _, _, _, .cPushout ha hwhA hb hwhB hc hwhC hf hg => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete ha
        obtain ⟨f2, hf2⟩ := hwhA
        obtain ⟨f3, hf3⟩ := bidirSynth_complete hb
        obtain ⟨f4, hf4⟩ := hwhB
        obtain ⟨f5, hf5⟩ := bidirSynth_complete hc
        obtain ⟨f6, hf6⟩ := hwhC
        obtain ⟨f7, hf7⟩ := bidirCheck_complete hf
        obtain ⟨f8, hf8⟩ := bidirCheck_complete hg
        let f := max (max (max f1 f2) (max f3 f4)) (max (max f5 f6) (max f7 f8))
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := by omega
        have hle2 : f2 ≤ f := by omega
        have hle3 : f3 ≤ f := by omega
        have hle4 : f4 ≤ f := by omega
        have hle5 : f5 ≤ f := by omega
        have hle6 : f6 ≤ f := by omega
        have hle7 : f7 ≤ f := by omega
        have hle8 : f8 ≤ f := by omega
        rw [bidir_unfold]; simp only [bidirStep, finish, CheckOutcome.bind,
          Ty.tshiftFast_eq,
          bidir_mono_ok hle1 hf1, whnfTy_mono_ok hle2 hf2,
          bidir_mono_ok hle3 hf3, whnfTy_mono_ok hle4 hf4,
          bidir_mono_ok hle5 hf5, whnfTy_mono_ok hle6 hf6,
          bidir_mono_ok hle7 hf7, bidir_mono_ok hle8 hf8]

  private theorem bidirCheck_complete {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {E : Ty d n},
        BidirCheck S Φ Γ t E → ∃ fuel, bidir fuel S Φ Γ t (some E) = .ok E
    | _, _, _, _, _, _, .inl hwh ht => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ht
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          whnfTy_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .inr hwh hu => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hu
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          whnfTy_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .lam hwh hA hconv ht => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirTyWf_complete hA
        obtain ⟨f3, hf3⟩ := hconv
        obtain ⟨f4, hf4⟩ := bidirCheck_complete ht
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, withLamExpected, CheckOutcome.bind, CheckOutcome.map,
          whnfTy_mono_ok h1 hf1, checkTyWf_mono_ok h2 hf2,
          convTy_mono_ok h3 hf3, ite_true, bidir_mono_ok h4 hf4]
    | _, _, _, _, _, _, .pair hwh ht hu => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ht
        obtain ⟨f3, hf3⟩ := bidirCheck_complete hu
        let f := max f1 (max f2 f3)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_max_left _ _
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          Ty.tsubst1Fast_eq,
          whnfTy_mono_ok h1 hf1, bidir_mono_ok h2 hf2, bidir_mono_ok h3 hf3]
    | _, _, _, _, _, _, .plam hwh ht h0 h1 => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ht
        obtain ⟨f3, hf3⟩ := h0
        obtain ⟨f4, hf4⟩ := h1
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have hle1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have hle2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hle3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hle4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, withExpected, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Tm.dsubst1Fast_eq, Ty.dsubst1Fast_eq,
          whnfTy_mono_ok hle1 hf1, bidir_mono_ok hle2 hf2,
          convTm_mono_ok hle3 hf3, convTm_mono_ok hle4 hf4, ite_true]
    | _, _, _, _, _, _, .abort hbot => by
        exact ⟨0, by rw [bidir_unfold]; simp [bidirStep, withExpected, entailsDec_of_cofEntails hbot]⟩
    | _, _, _, _, _, _, .split hcov ht hu hov => by
        obtain ⟨f1, hf1⟩ := bidirCheck_complete ht
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hu
        obtain ⟨f3, hf3⟩ := hov
        let f := max f1 (max f2 f3)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_max_left _ _
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, withExpected, entailsDec_of_cofEntails hcov, ite_true, CheckOutcome.bind,
          bidir_mono_ok h1 hf1, bidir_mono_ok h2 hf2, convTm_mono_ok h3 hf3]
    | _, _, _, _, _, _, .nil hwh => by
        obtain ⟨f1, hf1⟩ := hwh
        exact ⟨f1, by rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, hf1]⟩
    | _, _, _, _, _, _, .cons hwh hh ht => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hh
        obtain ⟨f3, hf3⟩ := bidirCheck_complete ht
        let f := max f1 (max f2 f3)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_max_left _ _
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          whnfTy_mono_ok h1 hf1, bidir_mono_ok h2 hf2, bidir_mono_ok h3 hf3]
    | _, _, _, _, _, _, .north hwh => by
        obtain ⟨f1, hf1⟩ := hwh
        exact ⟨f1, by rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, hf1]⟩
    | _, _, _, _, _, _, .south hwh => by
        obtain ⟨f1, hf1⟩ := hwh
        exact ⟨f1, by rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, hf1]⟩
    | _, _, _, _, _, _, .merid _ hwh ha => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ha
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          whnfTy_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .inTrunc hwh ha => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ha
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          whnfTy_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .squash _ hwh hx hy => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hx
        obtain ⟨f3, hf3⟩ := bidirCheck_complete hy
        let f := max f1 (max f2 f3)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_max_left _ _
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          whnfTy_mono_ok h1 hf1, bidir_mono_ok h2 hf2, bidir_mono_ok h3 hf3]
    | _, _, _, _, _, _, .idIn hwh hp hc => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hp
        obtain ⟨f3, hf3⟩ := hc
        let f := max f1 (max f2 f3)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_max_left _ _
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, FaceCtx.dshiftFast_eq, Cof.dshiftFast_eq, withExpected, CheckOutcome.bind,
          Ctx.dshiftFast_eq, Ty.dshiftFast_eq, Tm.dshiftFast_eq,
          whnfTy_mono_ok h1 hf1, bidir_mono_ok h2 hf2, convTm_mono_ok h3 hf3, ite_true]
    | _, _, _, _, _, _, .quotIn hwh ha => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ha
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          whnfTy_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .quotEq _ hwh ha0 ha1 hrel => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ha0
        obtain ⟨f3, hf3⟩ := bidirCheck_complete ha1
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hrel
        let f := max (max f1 f2) (max f3 f4)
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          Ty.tsubst2Fast_eq,
          whnfTy_mono_ok h1 hf1, bidir_mono_ok h2 hf2, bidir_mono_ok h3 hf3, bidir_mono_ok h4 hf4]
    | _, _, _, _, _, _, .quotTrunc _ _ hwh hx hy hp hq => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hx
        obtain ⟨f3, hf3⟩ := bidirCheck_complete hy
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hp
        obtain ⟨f5, hf5⟩ := bidirCheck_complete hq
        let f := max (max f1 f2) (max f3 (max f4 f5))
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have h5 : f5 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          Ty.dshiftFast_eq,
          whnfTy_mono_ok h1 hf1, bidir_mono_ok h2 hf2, bidir_mono_ok h3 hf3,
          bidir_mono_ok h4 hf4, bidir_mono_ok h5 hf5]
    | _, _, _, _, _, _, .inlP hwh ha => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete ha
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          whnfTy_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .inrP hwh hb => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hb
        refine ⟨max f1 f2, ?_⟩
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind, CheckOutcome.map,
          whnfTy_mono_ok (Nat.le_max_left f1 f2) hf1,
          bidir_mono_ok (Nat.le_max_right f1 f2) hf2]
    | _, _, _, _, _, _, .glueP _ hwh hf hg hc hcf hcg => by
        obtain ⟨f1, hf1⟩ := hwh
        obtain ⟨f2, hf2⟩ := bidirCheck_complete hf
        obtain ⟨f3, hf3⟩ := bidirCheck_complete hg
        obtain ⟨f4, hf4⟩ := bidirCheck_complete hc
        obtain ⟨f5, hf5⟩ := hcf
        obtain ⟨f6, hf6⟩ := hcg
        let f := max (max f1 (max f2 f3)) (max f4 (max f5 f6))
        refine ⟨f, ?_⟩
        have h1 : f1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have h2 : f2 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have h3 : f3 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have h4 : f4 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h5 : f5 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have h6 : f6 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        rw [bidir_unfold]; simp only [bidirStep, withExpected, CheckOutcome.bind,
          Ty.tshiftFast_eq,
          whnfTy_mono_ok h1 hf1, bidir_mono_ok h2 hf2, bidir_mono_ok h3 hf3,
          bidir_mono_ok h4 hf4, convTm_mono_ok h5 hf5, convTm_mono_ok h6 hf6,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    | _, _, _, _, _, _, .ofSynth hsw hs hc => by
        obtain ⟨f1, hf1⟩ := bidirSynth_complete hs
        obtain ⟨f2, hf2⟩ := hc
        exact ⟨max f1 f2, bidir_synth_to_check hsw hf1 hf2⟩
end

theorem checkTyWf_complete {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (h : BidirTyWf S Φ Γ A) : ∃ fuel, checkTyWf fuel S Φ Γ A = .ok () :=
  bidirTyWf_complete h

theorem inferType_complete {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {A : Ty d n} (h : BidirSynth S Φ Γ t A) :
    ∃ fuel, inferType fuel S Φ Γ t = .ok A :=
  bidirSynth_complete h

theorem checkType_complete {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {E : Ty d n} (h : BidirCheck S Φ Γ t E) :
    ∃ fuel, checkType fuel S Φ Γ t E = .ok () := by
  obtain ⟨f, hf⟩ := bidirCheck_complete h
  exact ⟨f, by simp [checkType, CheckOutcome.map, hf]⟩

theorem BidirTyWf_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} (hΓ : CtxWf S Φ Γ) (h : BidirTyWf S Φ Γ A) : TyWf S Φ Γ A := by
  obtain ⟨f, hf⟩ := checkTyWf_complete h
  exact checkTyWf_sound hSig f hΓ A hf

theorem BidirSynth_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {A : Ty d n} (hΓ : CtxWf S Φ Γ) (h : BidirSynth S Φ Γ t A) : HasType S Φ Γ t A := by
  obtain ⟨f, hf⟩ := inferType_complete h
  exact inferType_sound hSig f hΓ hf

theorem BidirCheck_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {E : Ty d n} (hΓ : CtxWf S Φ Γ) (hE : TyWf S Φ Γ E)
    (h : BidirCheck S Φ Γ t E) : HasType S Φ Γ t E := by
  obtain ⟨f, hf⟩ := checkType_complete h
  exact checkType_sound hSig f hΓ hE hf

end Algorithms

/-- `checkDecl` accepts whatever either way of comparing accepts, also when numbers are computed by
    unrolling every operation, with the same fuel. -/
theorem checkDecl_of_with [cmp : GlueCmp] {fuel : Nat} {S : Sig} {d : Decl}
    (h : checkDeclWith fuel S d = .ok ()) : checkDecl fuel S d = .ok () := by
  have hc : GlueCmp.Le cmp ⟨cmp.glue, .closed⟩ := { glue := rfl, lit := fun _ => rfl }
  have h := (checkDeclWith_le (w₁ := cmp) (w₂ := ⟨cmp.glue, .closed⟩) (Nat.le_refl fuel) S d).ok_eq h
  unfold checkDecl
  revert h
  cases cmp.glue with
  | asWritten => intro h; rw [h]; rfl
  | evaluated =>
      intro h
      cases checkDeclWith (cmp := .asWritten) fuel S d <;> simp only [CheckOutcome.orElse, h]

theorem checkDecl_complete {S : Sig} {d : Decl} (h : BidirDecl S d) :
    ∃ fuel, checkDecl fuel S d = .ok () := by
  suffices h : ∃ cmp : GlueCmp, ∃ fuel, checkDeclWith fuel S d = .ok () by
    obtain ⟨_, f, hf⟩ := h
    exact ⟨f, checkDecl_of_with hf⟩
  cases h with
  | @defDecl cmp _ _ _ htySc hbodySc hTy hBody =>
      obtain ⟨f1, hf1⟩ := checkTyWf_complete hTy
      obtain ⟨f2, hf2⟩ := checkType_complete hBody
      refine ⟨cmp, max f1 f2, ?_⟩
      simp only [checkDeclWith, Decl.lvlScoped, htySc, hbodySc, Bool.and_self,
        Bool.not_true, Bool.false_eq_true, ite_false, CheckOutcome.bind,
        checkTyWf_mono_ok (Nat.le_max_left f1 f2) hf1,
        checkType_mono_ok (Nat.le_max_right f1 f2) hf2]
  | @opaqueDecl cmp _ _ _ htySc hbodySc hTy hBody =>
      obtain ⟨f1, hf1⟩ := checkTyWf_complete hTy
      obtain ⟨f2, hf2⟩ := checkType_complete hBody
      refine ⟨cmp, max f1 f2, ?_⟩
      simp only [checkDeclWith, Decl.lvlScoped, htySc, hbodySc, Bool.and_self,
        Bool.not_true, Bool.false_eq_true, ite_false, CheckOutcome.bind,
        checkTyWf_mono_ok (Nat.le_max_left f1 f2) hf1,
        checkType_mono_ok (Nat.le_max_right f1 f2) hf2]
  | @axiomDecl cmp _ _ htySc hTy =>
      obtain ⟨f1, hf1⟩ := checkTyWf_complete hTy
      exact ⟨cmp, f1, by simp only [checkDeclWith, Decl.lvlScoped, htySc, Bool.and_true,
        Bool.not_true, Bool.false_eq_true, ite_false, CheckOutcome.bind, hf1]⟩

theorem checkSig_complete {S : Sig} (h : BidirSig S) :
    ∃ fuel, checkSig fuel S = .ok () := by
  induction h with
  | nil => exact ⟨0, checkSig_nil 0⟩
  | snoc _ hd ih =>
      obtain ⟨f1, hf1⟩ := ih
      obtain ⟨f2, hf2⟩ := checkDecl_complete hd
      refine ⟨max f1 f2, ?_⟩
      rw [checkSig_snoc]
      simp only [CheckOutcome.bind,
        checkSig_mono_ok (Nat.le_max_left f1 f2) hf1,
        checkDecl_mono_ok (Nat.le_max_right f1 f2) hf2]

theorem BidirDecl_sound {S : Sig} (hSig : SigWf S) {d : Decl} (h : BidirDecl S d) :
    SigWf (S.snoc d) := by
  obtain ⟨f, hf⟩ := checkDecl_complete h
  exact checkDecl_sound hSig f d hf

theorem BidirSig_sound {S : Sig} (h : BidirSig S) : SigWf S := by
  obtain ⟨f, hf⟩ := checkSig_complete h
  exact checkSig_sound f hf

/-! ## 5. Direct Conversion-Free Canonical β-Normal Completeness (`Canon*`) -/

mutual
  /-- Purely syntactic (conversion-free) canonical well-formed types across `F1`–`F4`. -/
  inductive CanonTy (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Prop where
    | empty {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : CanonTy S Φ Γ .empty
    | unit {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : CanonTy S Φ Γ .unit
    | bool {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : CanonTy S Φ Γ .bool
    | nat {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : CanonTy S Φ Γ .nat
    | sum {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
        CanonTy S Φ Γ A → CanonTy S Φ Γ B → CanonTy S Φ Γ (.sum A B)
    | pi {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
        CanonTy S Φ Γ A → CanonTy S Φ (.snoc Γ A) B → CanonTy S Φ Γ (.pi A B)
    | sigma {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
        CanonTy S Φ Γ A → CanonTy S Φ (.snoc Γ A) B → CanonTy S Φ Γ (.sigma A B)
    | pathP {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
        CanonTy S Φ.dshift Γ.dshift A →
        CanonCheck S Φ Γ a0 (A.dsubst1 .zero) →
        CanonCheck S Φ Γ a1 (A.dsubst1 .one) →
        CanonTy S Φ Γ (.pathP A a0 a1)
    | u {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : CanonTy S Φ Γ (.u l)
    | el {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {l : Lvl} :
        CanonSynth S Φ Γ a (.u l) →
        CanonTy S Φ Γ (.el a)
    | glue {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {φ : Cof d} {T B : Ty d n} {e : Tm d n} :
        CanonTy S (φ :: Φ) Γ T →
        CanonTy S Φ Γ B →
        CanonCheck S (φ :: Φ) Γ e (equivTy T B) →
        CanonTy S Φ Γ (.glue φ T e B)
    | list {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        CanonTy S Φ Γ A → CanonTy S Φ Γ (.list A)
    | s1 {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : CanonTy S Φ Γ .s1
    | susp {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        CanonTy S Φ Γ A → CanonTy S Φ Γ (.susp A)
    | trunc {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        CanonTy S Φ Γ A → CanonTy S Φ Γ (.trunc A)
    | id {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {a0 a1 : Tm d n} :
        CanonTy S Φ Γ A →
        CanonCheck S Φ Γ a0 A →
        CanonCheck S Φ Γ a1 A →
        CanonTy S Φ Γ (.id A a0 a1)
    | quot {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)} :
        CanonTy S Φ Γ A →
        CanonTy S Φ (.snoc (.snoc Γ A) A.tshift) R →
        CanonTy S Φ Γ (.quot A R)
    | pushout {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g : Tm d n} :
        CanonTy S Φ Γ A →
        CanonTy S Φ Γ B →
        CanonTy S Φ Γ C →
        CanonCheck S Φ Γ f (.pi C A.tshift) →
        CanonCheck S Φ Γ g (.pi C B.tshift) →
        CanonTy S Φ Γ (.pushout A B C f g)

  /-- Purely syntactic (conversion-free) canonical synthesizing derivations. -/
  inductive CanonSynth (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Ty d n → Prop where
    | var {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (x : Fin n) :
        CanonSynth S Φ Γ (.var x) (Γ.lookup x)
    | const {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {ls : List Lvl} {decl : Decl} :
        S.lookup c = some decl →
        ls.length = decl.levelParams →
        CanonSynth S Φ Γ (.const c ls) (decl.ty.lsubst ls).closedShift
    | emptyRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {t : Tm d n} :
        CanonTy S Φ (.snoc Γ .empty) C →
        CanonCheck S Φ Γ t .empty →
        CanonSynth S Φ Γ (.emptyRec C t) (C.tsubst1 t)
    | tt {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : CanonSynth S Φ Γ .tt .unit
    | true {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : CanonSynth S Φ Γ .true .bool
    | false {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : CanonSynth S Φ Γ .false .bool
    | boolRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {t u0 u1 : Tm d n} :
        CanonTy S Φ (.snoc Γ .bool) C →
        CanonCheck S Φ Γ t .bool →
        CanonCheck S Φ Γ u0 (C.tsubst1 .true) →
        CanonCheck S Φ Γ u1 (C.tsubst1 .false) →
        CanonSynth S Φ Γ (.boolRec C t u0 u1) (C.tsubst1 t)
    | zero {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : CanonSynth S Φ Γ .zero .nat
    | natLit {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (k : Nat) : CanonSynth S Φ Γ (.natLit k) .nat
    | succ {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} :
        CanonCheck S Φ Γ t .nat → CanonSynth S Φ Γ (.succ t) .nat
    | natRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {z t : Tm d n} {s : Tm d (n + 2)} :
        CanonTy S Φ (.snoc Γ .nat) C →
        CanonCheck S Φ Γ z (C.tsubst1 .zero) →
        CanonCheck S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        CanonCheck S Φ Γ t .nat →
        CanonSynth S Φ Γ (.natRec C z s t) (C.tsubst1 t)
    | sumRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {u v : Tm d (n + 1)} {t : Tm d n} {A B : Ty d n} :
        CanonSynth S Φ Γ t (.sum A B) →
        CanonTy S Φ (.snoc Γ (.sum A B)) C →
        CanonCheck S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        CanonCheck S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        CanonSynth S Φ Γ (.sumRec C u v t) (C.tsubst1 t)
    | lam {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {t : Tm d (n + 1)} {B : Ty d (n + 1)} :
        CanonTy S Φ Γ A →
        CanonSynth S Φ (.snoc Γ A) t B →
        CanonSynth S Φ Γ (.lam A t) (.pi A B)
    | app {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {f u : Tm d n} {A : Ty d n} {B : Ty d (n + 1)} :
        CanonSynth S Φ Γ f (.pi A B) →
        CanonCheck S Φ Γ u A →
        CanonSynth S Φ Γ (.app f u) (B.tsubst1 u)
    | fst {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {p : Tm d n} {A : Ty d n} {B : Ty d (n + 1)} :
        CanonSynth S Φ Γ p (.sigma A B) →
        CanonSynth S Φ Γ (.fst p) A
    | snd {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {p : Tm d n} {A : Ty d n} {B : Ty d (n + 1)} :
        CanonSynth S Φ Γ p (.sigma A B) →
        CanonSynth S Φ Γ (.snd p) (B.tsubst1 (.fst p))
    | papp {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {p : Tm d n} {r : Dim d}
        {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
        CanonSynth S Φ Γ p (.pathP A a0 a1) →
        CanonSynth S Φ Γ (.papp p r) (A.dsubst1 r)
    | com {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d}
        {φ : Cof d} {t : Tm (d + 1) n} :
        CanonTy S Φ.dshift Γ.dshift A →
        CanonCheck S (φ.dshift :: Φ.dshift) Γ.dshift t A →
        CanonCheck S Φ Γ (t.dsubst1 r) (A.dsubst1 r) →
        CanonSynth S Φ Γ (.com A r r' φ t (t.dsubst1 r)) (A.dsubst1 r')
    | fhcom {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {r r' : Dim d}
        {φ : Cof d} {t : Tm (d + 1) n} :
        A.hasFhcom = true →
        CanonTy S Φ Γ A →
        CanonCheck S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        CanonCheck S Φ Γ (t.dsubst1 r) A →
        CanonSynth S Φ Γ (.fhcom A r r' φ t (t.dsubst1 r)) A
    | ann {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        CanonTy S Φ Γ A →
        CanonCheck S Φ Γ t A →
        CanonSynth S Φ Γ (.ann t A) A
    | cEmpty {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : CanonSynth S Φ Γ (.cEmpty l) (.u l)
    | cUnit {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : CanonSynth S Φ Γ (.cUnit l) (.u l)
    | cBool {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : CanonSynth S Φ Γ (.cBool l) (.u l)
    | cNat {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : CanonSynth S Φ Γ (.cNat l) (.u l)
    | cU {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {l j : Lvl} :
        Lvl.Lt j l → CanonSynth S Φ Γ (.cU l j) (.u l)
    | cSum {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a b : Tm d n} {l1 l2 : Lvl} :
        CanonSynth S Φ Γ a (.u l1) →
        CanonSynth S Φ Γ b (.u l2) →
        CanonSynth S Φ Γ (.cSum a b) (.u (.lmax l1 l2))
    | cPi {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {b : Tm d (n + 1)} {l1 l2 : Lvl} :
        CanonSynth S Φ Γ a (.u l1) →
        CanonSynth S Φ (.snoc Γ (.el a)) b (.u l2) →
        CanonSynth S Φ Γ (.cPi a b) (.u (.lmax l1 l2))
    | cSigma {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {b : Tm d (n + 1)} {l1 l2 : Lvl} :
        CanonSynth S Φ Γ a (.u l1) →
        CanonSynth S Φ (.snoc Γ (.el a)) b (.u l2) →
        CanonSynth S Φ Γ (.cSigma a b) (.u (.lmax l1 l2))
    | cPathP {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm (d + 1) n} {a0 a1 : Tm d n} {l : Lvl} :
        CanonSynth S Φ.dshift Γ.dshift a (.u l) →
        CanonCheck S Φ Γ a0 (.el (a.dsubst1 .zero)) →
        CanonCheck S Φ Γ a1 (.el (a.dsubst1 .one)) →
        CanonSynth S Φ Γ (.cPathP a a0 a1) (.u l)
    | cGlue {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {φ : Cof d} {t e b : Tm d n} {l : Lvl} :
        CanonSynth S Φ Γ b (.u l) →
        CanonCheck S (φ :: Φ) Γ t (.u l) →
        CanonCheck S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) →
        CanonSynth S Φ Γ (.cGlue φ t e b) (.u l)
    | lift {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {l : Lvl} :
        CanonSynth S Φ Γ a (.u l) →
        CanonSynth S Φ Γ (.lift a) (.u (.succ l))
    | listRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {z xs : Tm d n} {c : Tm d (n + 3)} {A : Ty d n} :
        CanonSynth S Φ Γ xs (.list A) →
        CanonTy S Φ (.snoc Γ (.list A)) C →
        CanonCheck S Φ Γ z (C.tsubst1 .nil) →
        CanonCheck S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
          c (C.tsubst TSub.listStep) →
        CanonSynth S Φ Γ (.listRec C z c xs) (C.tsubst1 xs)
    | cList {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {l : Lvl} :
        CanonSynth S Φ Γ a (.u l) →
        CanonSynth S Φ Γ (.cList a) (.u l)
    | base {d n} {Φ : FaceCtx d} {Γ : Ctx d n} : CanonSynth S Φ Γ .base .s1
    | loop {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (r : Dim d) : CanonSynth S Φ Γ (.loop r) .s1
    | s1Rec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {b x : Tm d n} {l : Tm (d + 1) n} :
        CanonTy S Φ (.snoc Γ .s1) C →
        CanonCheck S Φ Γ b (C.tsubst1 .base) →
        CanonCheck S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))) →
        l.dsubst1 .zero = b →
        l.dsubst1 .one = b →
        CanonCheck S Φ Γ x .s1 →
        CanonSynth S Φ Γ (.s1Rec C b l x) (C.tsubst1 x)
    | cS1 {d n} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) : CanonSynth S Φ Γ (.cS1 l) (.u l)
    | suspRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {nTerm sTerm x : Tm d n} {m : Tm (d + 1) (n + 1)} {A : Ty d n} :
        CanonSynth S Φ Γ x (.susp A) →
        CanonTy S Φ (.snoc Γ (.susp A)) C →
        CanonCheck S Φ Γ nTerm (C.tsubst1 .north) →
        CanonCheck S Φ Γ sTerm (C.tsubst1 .south) →
        CanonCheck S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid) →
        m.dsubst1 .zero = nTerm.tshift →
        m.dsubst1 .one = sTerm.tshift →
        CanonSynth S Φ Γ (.suspRec C nTerm sTerm m x) (C.tsubst1 x)
    | coeSusp {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        CanonTy S Φ.dshift Γ.dshift A →
        CanonCheck S Φ Γ b (.susp (A.dsubst1 r)) →
        CanonSynth S Φ Γ (.coeSusp A r r' b) (.susp (A.dsubst1 r'))
    | cSusp {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {l : Lvl} :
        CanonSynth S Φ Γ a (.u l) →
        CanonSynth S Φ Γ (.cSusp a) (.u l)
    | truncRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {f : Tm d (n + 1)} {sq x : Tm d n} {A : Ty d n} :
        CanonSynth S Φ Γ x (.trunc A) →
        CanonTy S Φ (.snoc Γ (.trunc A)) C →
        CanonCheck S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub) →
        CanonCheck S Φ Γ sq (truncSqTy A C) →
        CanonSynth S Φ Γ (.truncRec C f sq x) (C.tsubst1 x)
    | coeTrunc {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        CanonTy S Φ.dshift Γ.dshift A →
        CanonCheck S Φ Γ b (.trunc (A.dsubst1 r)) →
        CanonSynth S Φ Γ (.coeTrunc A r r' b) (.trunc (A.dsubst1 r'))
    | cTrunc {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {l : Lvl} :
        CanonSynth S Φ Γ a (.u l) →
        CanonSynth S Φ Γ (.cTrunc a) (.u l)
    | idRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty d n} {a0 a1 dTerm e : Tm d n} {C : Ty d (n + 2)} :
        CanonTy S Φ Γ A →
        CanonCheck S Φ Γ a0 A →
        CanonTy S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C →
        CanonCheck S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)) →
        CanonSynth S Φ Γ e (.id A a0 a1) →
        CanonSynth S Φ Γ (.idRec A a0 C dTerm e) (C.tsubst2 a1 e)
    | coeId {d n} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        CanonTy S Φ.dshift Γ.dshift A →
        CanonCheck S Φ.dshift Γ.dshift a0 A →
        CanonCheck S Φ.dshift Γ.dshift a1 A →
        CanonCheck S Φ Γ b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) →
        CanonSynth S Φ Γ (.coeId A a0 a1 r r' b) (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r'))
    | cId {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a a0 a1 : Tm d n} {l : Lvl} :
        CanonSynth S Φ Γ a (.u l) →
        CanonCheck S Φ Γ a0 (.el a) →
        CanonCheck S Φ Γ a1 (.el a) →
        CanonSynth S Φ Γ (.cId a a0 a1) (.u l)
    | quotRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {f : Tm d (n + 1)} {eq tr x : Tm d n} {A : Ty d n} {R : Ty d (n + 2)} :
        CanonSynth S Φ Γ x (.quot A R) →
        CanonTy S Φ (.snoc Γ (.quot A R)) C →
        CanonCheck S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub) →
        CanonCheck S Φ Γ eq (quotEqTy A R C f) →
        CanonCheck S Φ Γ tr (quotSetTy A R C) →
        CanonSynth S Φ Γ (.quotRec C f eq tr x) (C.tsubst1 x)
    | coeQuot {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)}
        {r r' : Dim d} {b : Tm d n} :
        CanonTy S Φ.dshift Γ.dshift A →
        CanonTy S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R →
        CanonCheck S Φ Γ b (.quot (A.dsubst1 r) (R.dsubst1 r)) →
        CanonSynth S Φ Γ (.coeQuot A R r r' b) (.quot (A.dsubst1 r') (R.dsubst1 r'))
    | cQuot {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {r : Tm d (n + 2)} {l1 l2 : Lvl} :
        CanonSynth S Φ Γ a (.u l1) →
        CanonSynth S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) r (.u l2) →
        CanonSynth S Φ Γ (.cQuot a r) (.u (.lmax l1 l2))
    | pushoutRec {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {M : Ty d (n + 1)}
        {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)} {x : Tm d n}
        {A B C : Ty d n} {f g : Tm d n} :
        CanonSynth S Φ Γ x (.pushout A B C f g) →
        CanonTy S Φ (.snoc Γ (.pushout A B C f g)) M →
        CanonCheck S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub) →
        CanonCheck S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub) →
        CanonCheck S Φ.dshift (.snoc Γ.dshift C.dshift) fg
          (M.dshift.tsubst (TSub.gluePSub f g)) →
        fg.dsubst1 .zero = fl.tsubst (TSub.appVarSub f) →
        fg.dsubst1 .one = fr.tsubst (TSub.appVarSub g) →
        CanonSynth S Φ Γ (.pushoutRec M fl fr fg x) (M.tsubst1 x)
    | coePushout {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty (d + 1) n}
        {f g : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        CanonTy S Φ.dshift Γ.dshift A →
        CanonTy S Φ.dshift Γ.dshift B →
        CanonTy S Φ.dshift Γ.dshift C →
        CanonCheck S Φ.dshift Γ.dshift f (.pi C A.tshift) →
        CanonCheck S Φ.dshift Γ.dshift g (.pi C B.tshift) →
        CanonCheck S Φ Γ b
          (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) →
        CanonSynth S Φ Γ (.coePushout A B C f g r r' b)
          (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r'))
    | cPushout {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a b c f g : Tm d n} {l1 l2 l3 : Lvl} :
        CanonSynth S Φ Γ a (.u l1) →
        CanonSynth S Φ Γ b (.u l2) →
        CanonSynth S Φ Γ c (.u l3) →
        CanonCheck S Φ Γ f (.pi (.el c) (Ty.el a).tshift) →
        CanonCheck S Φ Γ g (.pi (.el c) (Ty.el b).tshift) →
        CanonSynth S Φ Γ (.cPushout a b c f g) (.u (.lmax l1 (.lmax l2 l3)))

  /-- Purely syntactic (conversion-free) canonical checking derivations. -/
  inductive CanonCheck (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Ty d n → Prop where
    | inl {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A B : Ty d n} :
        CanonCheck S Φ Γ t A → CanonCheck S Φ Γ (.inl t) (.sum A B)
    | inr {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {u : Tm d n} {A B : Ty d n} :
        CanonCheck S Φ Γ u B → CanonCheck S Φ Γ (.inr u) (.sum A B)
    | lam {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t : Tm d (n + 1)} :
        CanonTy S Φ Γ A →
        CanonCheck S Φ (.snoc Γ A) t B →
        CanonCheck S Φ Γ (.lam A t) (.pi A B)
    | pair {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} {B : Ty d (n + 1)} :
        CanonCheck S Φ Γ t A →
        CanonCheck S Φ Γ u (B.tsubst1 t) →
        CanonCheck S Φ Γ (.pair t u) (.sigma A B)
    | plam {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm (d + 1) n} {A : Ty (d + 1) n} :
        CanonCheck S Φ.dshift Γ.dshift t A →
        CanonCheck S Φ Γ (.plam t) (.pathP A (t.dsubst1 .zero) (t.dsubst1 .one))
    | abort {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {E : Ty d n} :
        CofEntails Φ .cbot → CanonCheck S Φ Γ .abort E
    | split {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {t : Tm d n} {E : Ty d n} :
        CofEntails Φ (.cor φ ψ) →
        CanonCheck S (φ :: Φ) Γ t E →
        CanonCheck S (ψ :: Φ) Γ t E →
        CanonCheck S Φ Γ (.split φ t ψ t) E
    | nil {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        CanonCheck S Φ Γ .nil (.list A)
    | cons {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {hd tl : Tm d n} {A : Ty d n} :
        CanonCheck S Φ Γ hd A →
        CanonCheck S Φ Γ tl (.list A) →
        CanonCheck S Φ Γ (.cons hd tl) (.list A)
    | north {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        CanonCheck S Φ Γ .north (.susp A)
    | south {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        CanonCheck S Φ Γ .south (.susp A)
    | merid {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} (r : Dim d) {A : Ty d n} :
        CanonCheck S Φ Γ a A →
        CanonCheck S Φ Γ (.merid a r) (.susp A)
    | inTrunc {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {A : Ty d n} :
        CanonCheck S Φ Γ a A →
        CanonCheck S Φ Γ (.inTrunc a) (.trunc A)
    | squash {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {x y : Tm d n} (r : Dim d) {A : Ty d n} :
        CanonCheck S Φ Γ x (.trunc A) →
        CanonCheck S Φ Γ y (.trunc A) →
        CanonCheck S Φ Γ (.squash x y r) (.trunc A)
    | idInBot {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {p : Tm d n}
        {A : Ty d n} {a0 a1 : Tm d n} :
        CanonCheck S Φ Γ p (.pathP A.dshift a0 a1) →
        CanonCheck S Φ Γ (.idIn .cbot p) (.id A a0 a1)
    | idInConst {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {φ : Cof d} {a0 : Tm d n}
        {A : Ty d n} :
        CanonCheck S Φ.dshift Γ.dshift a0.dshift A.dshift →
        noLazyHead a0 = true →
        CanonCheck S Φ Γ (.idIn φ (.plam a0.dshift)) (.id A a0 a0)
    | quotIn {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {A : Ty d n} {R : Ty d (n + 2)} :
        CanonCheck S Φ Γ a A →
        CanonCheck S Φ Γ (.quotIn a) (.quot A R)
    | quotEq {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a0 a1 rel : Tm d n} (r : Dim d)
        {A : Ty d n} {R : Ty d (n + 2)} :
        CanonCheck S Φ Γ a0 A →
        CanonCheck S Φ Γ a1 A →
        CanonCheck S Φ Γ rel (R.tsubst2 a0 a1) →
        CanonCheck S Φ Γ (.quotEq a0 a1 rel r) (.quot A R)
    | quotTrunc {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {x y p q : Tm d n} (r s : Dim d)
        {A : Ty d n} {R : Ty d (n + 2)} :
        CanonCheck S Φ Γ x (.quot A R) →
        CanonCheck S Φ Γ y (.quot A R) →
        CanonCheck S Φ Γ p (.pathP (Ty.quot A R).dshift x y) →
        CanonCheck S Φ Γ q (.pathP (Ty.quot A R).dshift x y) →
        CanonCheck S Φ Γ (.quotTrunc x y p q r s) (.quot A R)
    | inlP {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n}
        {A B C : Ty d n} {f g : Tm d n} :
        CanonCheck S Φ Γ a A →
        CanonCheck S Φ Γ (.inlP a) (.pushout A B C f g)
    | inrP {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {b : Tm d n}
        {A B C : Ty d n} {f g : Tm d n} :
        CanonCheck S Φ Γ b B →
        CanonCheck S Φ Γ (.inrP b) (.pushout A B C f g)
    | glueP {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {f g c : Tm d n} (r : Dim d)
        {A B C : Ty d n} :
        CanonCheck S Φ Γ f (.pi C A.tshift) →
        CanonCheck S Φ Γ g (.pi C B.tshift) →
        CanonCheck S Φ Γ c C →
        CanonCheck S Φ Γ (.glueP f g c r) (.pushout A B C f g)
    | ofSynth {d n} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        usesSynthSwitch t = true →
        CanonSynth S Φ Γ t A →
        CanonCheck S Φ Γ t A
end

inductive CanonDecl (S : Sig) : Decl → Prop where
  | defDecl {ty : Ty 0 0} {body : Tm 0 0} {u : Nat} :
      ty.lvlScoped u = true → body.lvlScoped u = true →
      CanonTy S [] .nil ty → CanonCheck S [] .nil body ty → CanonDecl S ⟨ty, .defDecl body, u⟩
  | opaqueDecl {ty : Ty 0 0} {body : Tm 0 0} {u : Nat} :
      ty.lvlScoped u = true → body.lvlScoped u = true →
      CanonTy S [] .nil ty → CanonCheck S [] .nil body ty → CanonDecl S ⟨ty, .opaqueDecl body, u⟩
  | axiomDecl {ty : Ty 0 0} {u : Nat} :
      ty.lvlScoped u = true →
      CanonTy S [] .nil ty → CanonDecl S ⟨ty, .axiomDecl, u⟩

inductive CanonSig : Sig → Prop where
  | nil : CanonSig .nil
  | snoc {S : Sig} {d : Decl} : CanonSig S → CanonDecl S d → CanonSig (S.snoc d)

mutual
  theorem canonTy_to_bidir [GlueCmp] {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n},
        CanonTy S Φ Γ A → BidirTyWf S Φ Γ A
    | _, _, _, _, _, .empty => .empty
    | _, _, _, _, _, .unit => .unit
    | _, _, _, _, _, .bool => .bool
    | _, _, _, _, _, .nat => .nat
    | _, _, _, _, _, .sum hA hB => .sum (canonTy_to_bidir hA) (canonTy_to_bidir hB)
    | _, _, _, _, _, .pi hA hB => .pi (canonTy_to_bidir hA) (canonTy_to_bidir hB)
    | _, _, _, _, _, .sigma hA hB => .sigma (canonTy_to_bidir hA) (canonTy_to_bidir hB)
    | _, _, _, _, _, .pathP hA h0 h1 => .pathP (canonTy_to_bidir hA) (canonCheck_to_bidir h0) (canonCheck_to_bidir h1)
    | _, _, _, _, _, .u l => .u l
    | _, _, _, _, _, .el ha => .el (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
    | _, _, _, _, _, .glue hT hB he => .glue (canonTy_to_bidir hT) (canonTy_to_bidir hB) (canonCheck_to_bidir he)
    | _, _, _, _, _, .list hA => .list (canonTy_to_bidir hA)
    | _, _, _, _, _, .s1 => .s1
    | _, _, _, _, _, .susp hA => .susp (canonTy_to_bidir hA)
    | _, _, _, _, _, .trunc hA => .trunc (canonTy_to_bidir hA)
    | _, _, _, _, _, .id hA h0 h1 => .id (canonTy_to_bidir hA) (canonCheck_to_bidir h0) (canonCheck_to_bidir h1)
    | _, _, _, _, _, .quot hA hR => .quot (canonTy_to_bidir hA) (canonTy_to_bidir hR)
    | _, _, _, _, _, .pushout hA hB hC hf hg =>
        .pushout (canonTy_to_bidir hA) (canonTy_to_bidir hB) (canonTy_to_bidir hC)
          (canonCheck_to_bidir hf) (canonCheck_to_bidir hg)

  theorem canonSynth_to_bidir [GlueCmp] {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        CanonSynth S Φ Γ t A → BidirSynth S Φ Γ t A
    | _, _, _, _, _, _, .var x => .var x
    | _, _, _, _, _, _, .const hlu hlen => .const hlu hlen
    | _, _, _, _, _, _, .emptyRec hC ht => .emptyRec (canonTy_to_bidir hC) (canonCheck_to_bidir ht)
    | _, _, _, _, _, _, .tt => .tt
    | _, _, _, _, _, _, .true => .true
    | _, _, _, _, _, _, .false => .false
    | _, _, _, _, _, _, .boolRec hC ht hu0 hu1 =>
        .boolRec (canonTy_to_bidir hC) (canonCheck_to_bidir ht)
          (canonCheck_to_bidir hu0) (canonCheck_to_bidir hu1)
    | _, _, _, _, _, _, .zero => .zero
    | _, _, _, _, _, _, .natLit k => .natLit k
    | _, _, _, _, _, _, .succ ht => .succ (canonCheck_to_bidir ht)
    | _, _, _, _, _, _, .natRec hC hz hs ht =>
        .natRec (canonTy_to_bidir hC) (canonCheck_to_bidir hz)
          (canonCheck_to_bidir hs) (canonCheck_to_bidir ht)
    | _, _, _, _, _, _, .sumRec ht hC hu hv =>
        .sumRec (canonSynth_to_bidir ht) (whnfTyOk_sum S _ _ _ _)
          (canonTy_to_bidir hC) (canonCheck_to_bidir hu) (canonCheck_to_bidir hv)
    | _, _, _, _, _, _, .lam hA ht => .lam (canonTy_to_bidir hA) (canonSynth_to_bidir ht)
    | _, _, _, _, _, _, .app hf hu =>
        .app (canonSynth_to_bidir hf) (whnfTyOk_pi S _ _ _ _) (canonCheck_to_bidir hu)
    | _, _, _, _, _, _, .fst hp => .fst (canonSynth_to_bidir hp) (whnfTyOk_sigma S _ _ _ _)
    | _, _, _, _, _, _, .snd hp => .snd (canonSynth_to_bidir hp) (whnfTyOk_sigma S _ _ _ _)
    | _, _, _, _, _, _, .papp hp => .papp (canonSynth_to_bidir hp) (whnfTyOk_pathP S _ _ _ _ _)
    | _, _, _, _, _, _, .com hA ht hb =>
        .com (canonTy_to_bidir hA) (canonCheck_to_bidir ht) (canonCheck_to_bidir hb)
          (convTmOk_refl S _ _ _ _)
    | _, _, _, _, _, _, .fhcom hdisc hA ht hb =>
        .fhcom hdisc (canonTy_to_bidir hA) (canonCheck_to_bidir ht) (canonCheck_to_bidir hb)
          (convTmOk_refl S _ _ _ _)
    | _, _, _, _, _, _, .ann hA ht => .ann (canonTy_to_bidir hA) (canonCheck_to_bidir ht)
    | _, _, _, _, _, _, .cEmpty l => .cEmpty l
    | _, _, _, _, _, _, .cUnit l => .cUnit l
    | _, _, _, _, _, _, .cBool l => .cBool l
    | _, _, _, _, _, _, .cNat l => .cNat l
    | _, _, _, _, _, _, .cU hlt => .cU hlt
    | _, _, _, _, _, _, .cSum ha hb =>
        .cSum (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
          (canonSynth_to_bidir hb) (whnfTyOk_u S _ _ _)
    | _, _, _, _, _, _, .cPi ha hb =>
        .cPi (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
          (canonSynth_to_bidir hb) (whnfTyOk_u S _ _ _)
    | _, _, _, _, _, _, .cSigma ha hb =>
        .cSigma (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
          (canonSynth_to_bidir hb) (whnfTyOk_u S _ _ _)
    | _, _, _, _, _, _, .cPathP ha ha0 ha1 =>
        .cPathP (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
          (canonCheck_to_bidir ha0) (canonCheck_to_bidir ha1)
    | _, _, _, _, _, _, .cGlue hb ht he =>
        .cGlue (canonSynth_to_bidir hb) (whnfTyOk_u S _ _ _)
          (canonCheck_to_bidir ht) (canonCheck_to_bidir he)
    | _, _, _, _, _, _, .lift ha => .lift (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
    | _, _, _, _, _, _, .listRec hxs hC hz hc =>
        .listRec (canonSynth_to_bidir hxs) (whnfTyOk_list S _ _ _)
          (canonTy_to_bidir hC) (canonCheck_to_bidir hz) (canonCheck_to_bidir hc)
    | _, _, _, _, _, _, .cList ha => .cList (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
    | _, _, _, _, _, _, .base => .base
    | _, _, _, _, _, _, .loop r => .loop r
    | _, _, _, _, _, _, .s1Rec hC hb hl h0 h1 hx =>
        .s1Rec (canonTy_to_bidir hC) (canonCheck_to_bidir hb) (canonCheck_to_bidir hl)
          (h0 ▸ convTmOk_refl S _ _ _ _) (h1 ▸ convTmOk_refl S _ _ _ _)
          (canonCheck_to_bidir hx)
    | _, _, _, _, _, _, .cS1 l => .cS1 l
    | _, _, _, _, _, _, .suspRec hx hC hn hs hm h0 h1 =>
        .suspRec (canonSynth_to_bidir hx) (whnfTyOk_susp S _ _ _)
          (canonTy_to_bidir hC) (canonCheck_to_bidir hn) (canonCheck_to_bidir hs)
          (canonCheck_to_bidir hm)
          (h0 ▸ convTmOk_refl S _ _ _ _) (h1 ▸ convTmOk_refl S _ _ _ _)
    | _, _, _, _, _, _, .coeSusp hA hb =>
        .coeSusp (canonTy_to_bidir hA) (canonCheck_to_bidir hb)
    | _, _, _, _, _, _, .cSusp ha =>
        .cSusp (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
    | _, _, _, _, _, _, .truncRec hx hC hf hsq =>
        .truncRec (canonSynth_to_bidir hx) (whnfTyOk_trunc S _ _ _)
          (canonTy_to_bidir hC) (canonCheck_to_bidir hf) (canonCheck_to_bidir hsq)
    | _, _, _, _, _, _, .coeTrunc hA hb =>
        .coeTrunc (canonTy_to_bidir hA) (canonCheck_to_bidir hb)
    | _, _, _, _, _, _, .cTrunc ha =>
        .cTrunc (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
    | _, _, _, _, _, _, .idRec hA h0 hC hd he =>
        .idRec (canonTy_to_bidir hA) (canonCheck_to_bidir h0) (canonTy_to_bidir hC)
          (canonCheck_to_bidir hd) (canonSynth_to_bidir he) (whnfTyOk_id S _ _ _ _ _)
          (convTyOk_refl S _ _ _) (convTmOk_refl S _ _ _ _)
    | _, _, _, _, _, _, .coeId hA h0 h1 hb =>
        .coeId (canonTy_to_bidir hA) (canonCheck_to_bidir h0) (canonCheck_to_bidir h1)
          (canonCheck_to_bidir hb)
    | _, _, _, _, _, _, .cId ha h0 h1 =>
        .cId (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
          (canonCheck_to_bidir h0) (canonCheck_to_bidir h1)
    | _, _, _, _, _, _, .quotRec hx hC hf heq htr =>
        .quotRec (canonSynth_to_bidir hx) (whnfTyOk_quot S _ _ _ _)
          (canonTy_to_bidir hC) (canonCheck_to_bidir hf)
          (canonCheck_to_bidir heq) (canonCheck_to_bidir htr)
    | _, _, _, _, _, _, .coeQuot hA hR hb =>
        .coeQuot (canonTy_to_bidir hA) (canonTy_to_bidir hR) (canonCheck_to_bidir hb)
    | _, _, _, _, _, _, .cQuot ha hr =>
        .cQuot (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
          (canonSynth_to_bidir hr) (whnfTyOk_u S _ _ _)
    | _, _, _, _, _, _, .pushoutRec hx hM hfl hfr hfg h0 h1 =>
        .pushoutRec (canonSynth_to_bidir hx) (whnfTyOk_pushout S _ _ _ _ _ _ _)
          (canonTy_to_bidir hM) (canonCheck_to_bidir hfl)
          (canonCheck_to_bidir hfr) (canonCheck_to_bidir hfg)
          (by rw [h0]; exact convTmOk_refl S _ _ _ _)
          (by rw [h1]; exact convTmOk_refl S _ _ _ _)
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb =>
        .coePushout (canonTy_to_bidir hA) (canonTy_to_bidir hB) (canonTy_to_bidir hC)
          (canonCheck_to_bidir hf) (canonCheck_to_bidir hg) (canonCheck_to_bidir hb)
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg =>
        .cPushout (canonSynth_to_bidir ha) (whnfTyOk_u S _ _ _)
          (canonSynth_to_bidir hb) (whnfTyOk_u S _ _ _)
          (canonSynth_to_bidir hc) (whnfTyOk_u S _ _ _)
          (canonCheck_to_bidir hf) (canonCheck_to_bidir hg)

  theorem canonCheck_to_bidir [GlueCmp] {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {E : Ty d n},
        CanonCheck S Φ Γ t E → BidirCheck S Φ Γ t E
    | _, _, _, _, _, _, .inl ht => .inl (whnfTyOk_sum S _ _ _ _) (canonCheck_to_bidir ht)
    | _, _, _, _, _, _, .inr hu => .inr (whnfTyOk_sum S _ _ _ _) (canonCheck_to_bidir hu)
    | _, _, _, _, _, _, .lam hA ht =>
        .lam (whnfTyOk_pi S _ _ _ _) (canonTy_to_bidir hA)
          (convTyOk_refl S _ _ _) (canonCheck_to_bidir ht)
    | _, _, _, _, _, _, .pair ht hu =>
        .pair (whnfTyOk_sigma S _ _ _ _) (canonCheck_to_bidir ht) (canonCheck_to_bidir hu)
    | _, _, _, _, _, _, .plam ht =>
        .plam (whnfTyOk_pathP S _ _ _ _ _) (canonCheck_to_bidir ht)
          (convTmOk_refl S _ _ _ _) (convTmOk_refl S _ _ _ _)
    | _, _, _, _, _, _, .abort hbot => .abort hbot
    | _, _, _, _, _, _, .split hcov ht hu =>
        .split hcov (canonCheck_to_bidir ht) (canonCheck_to_bidir hu)
          (convTmOk_refl S _ _ _ _)
    | _, _, _, _, _, _, .nil => .nil (whnfTyOk_list S _ _ _)
    | _, _, _, _, _, _, .cons hh ht =>
        .cons (whnfTyOk_list S _ _ _) (canonCheck_to_bidir hh) (canonCheck_to_bidir ht)
    | _, _, _, _, _, _, .north => .north (whnfTyOk_susp S _ _ _)
    | _, _, _, _, _, _, .south => .south (whnfTyOk_susp S _ _ _)
    | _, _, _, _, _, _, .merid r ha => .merid r (whnfTyOk_susp S _ _ _) (canonCheck_to_bidir ha)
    | _, _, _, _, _, _, .inTrunc ha => .inTrunc (whnfTyOk_trunc S _ _ _) (canonCheck_to_bidir ha)
    | _, _, _, _, _, _, .squash r hx hy =>
        .squash r (whnfTyOk_trunc S _ _ _) (canonCheck_to_bidir hx) (canonCheck_to_bidir hy)
    | _, _, _, _, _, _, .idInBot hp =>
        .idIn (whnfTyOk_id S _ _ _ _ _) (canonCheck_to_bidir hp) ⟨1, convTm_cbot 0 S _ _ _ _ _⟩
    | _, _, _, _, _, _, .idInConst (a0 := a0) ha0 hn =>
        have h0 : a0.dshift.dsubst1 .zero = a0 := Tm.dsubst1_dshift a0 .zero
        have h1 : a0.dshift.dsubst1 .one = a0 := Tm.dsubst1_dshift a0 .one
        have hp : BidirCheck S _ _ (.plam a0.dshift) (.pathP _ a0 a0) :=
          .plam (whnfTyOk_pathP S _ _ _ _ _) (canonCheck_to_bidir ha0)
            (by rw [h0]; exact convTmOk_refl S _ _ _ _)
            (by rw [h1]; exact convTmOk_refl S _ _ _ _)
        .idIn (whnfTyOk_id S _ _ _ _ _) hp ⟨2, convTm_papp_plam_const S _ _ hn _⟩
    | _, _, _, _, _, _, .quotIn ha => .quotIn (whnfTyOk_quot S _ _ _ _) (canonCheck_to_bidir ha)
    | _, _, _, _, _, _, .quotEq r ha0 ha1 hrel =>
        .quotEq r (whnfTyOk_quot S _ _ _ _) (canonCheck_to_bidir ha0)
          (canonCheck_to_bidir ha1) (canonCheck_to_bidir hrel)
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq =>
        .quotTrunc r s (whnfTyOk_quot S _ _ _ _) (canonCheck_to_bidir hx)
          (canonCheck_to_bidir hy) (canonCheck_to_bidir hp) (canonCheck_to_bidir hq)
    | _, _, _, _, _, _, .inlP ha => .inlP (whnfTyOk_pushout S _ _ _ _ _ _ _) (canonCheck_to_bidir ha)
    | _, _, _, _, _, _, .inrP hb => .inrP (whnfTyOk_pushout S _ _ _ _ _ _ _) (canonCheck_to_bidir hb)
    | _, _, _, _, _, _, .glueP r hf hg hc =>
        .glueP r (whnfTyOk_pushout S _ _ _ _ _ _ _) (canonCheck_to_bidir hf)
          (canonCheck_to_bidir hg) (canonCheck_to_bidir hc)
          (convTmOk_refl S _ _ _ _) (convTmOk_refl S _ _ _ _)
    | _, _, _, _, _, _, .ofSynth hsw hs =>
        .ofSynth hsw (canonSynth_to_bidir hs) (convTyOk_refl S _ _ _)
end

theorem canonDecl_to_bidir {S : Sig} {d : Decl} (h : CanonDecl S d) : BidirDecl S d := by
  letI : GlueCmp := .asWritten
  cases h with
  | defDecl htySc hbodySc hTy hB =>
      exact .defDecl htySc hbodySc (canonTy_to_bidir hTy) (canonCheck_to_bidir hB)
  | opaqueDecl htySc hbodySc hTy hB =>
      exact .opaqueDecl htySc hbodySc (canonTy_to_bidir hTy) (canonCheck_to_bidir hB)
  | axiomDecl htySc hTy =>
      exact .axiomDecl htySc (canonTy_to_bidir hTy)

theorem canonSig_to_bidir {S : Sig} (h : CanonSig S) : BidirSig S := by
  induction h with
  | nil => exact .nil
  | snoc _ hd ih => exact .snoc ih (canonDecl_to_bidir hd)

/-- Direct conversion-free completeness: every canonical β-normal annotated signature
    is accepted by `checkSig` at some finite fuel budget. -/
theorem canonSig_complete {S : Sig} (h : CanonSig S) :
    ∃ fuel, checkSig fuel S = .ok () :=
  checkSig_complete (canonSig_to_bidir h)

/-! ## 6. Formal Bidirectional Annotation Boundary Counterexample -/

/-- `fst (pair zero zero)` is declaratively well-typed at `Nat` in `HasType`. -/
theorem unannotated_beta_redex_hasType :
    HasType .nil (d := 0) [] .nil (.fst (.pair .zero .zero)) .nat :=
  .fst (.pair (B := .nat) (.nat .nil) (.nat (.snoc .nil (.nat .nil))) (.zero .nil) (.zero .nil))

/-- Yet the bidirectional checker rejects the unannotated β-redex `fst (pair zero zero)`
    with `.error .cannotInfer` for *every* `fuel : Nat` (establishing why `L5` completeness
    must quantify over annotated bidirectional derivations rather than raw `HasType`). -/
theorem unannotated_beta_redex_uncheckable [GlueCmp] (fuel : Nat) :
    checkType fuel .nil (d := 0) [] .nil (.fst (.pair .zero .zero)) .nat =
      .error .cannotInfer := by
  rfl

/-- Adding an explicit type annotation restores bidirectional checkability. -/
theorem annotated_beta_redex_checkable [GlueCmp] :
    ∃ fuel,
      checkType fuel .nil (d := 0) [] .nil
        (.fst (.ann (.pair .zero .zero) (.sigma .nat .nat))) .nat = .ok () :=
  ⟨1, rfl⟩

end Feijoa.Kernel
