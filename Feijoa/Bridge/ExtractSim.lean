import Feijoa.Kernel.Eval.Base
import Feijoa.Kernel.Eval.Mono
import Feijoa.Extract.Reduce

/-!
# Extraction-vs-Kernel Weak-Head Simulation (`Feijoa.Bridge.ExtractSim`)

Proves that extraction's face-free weak-head normalizers (`Feijoa.Extract.extWhnfTm`,
`Feijoa.Extract.extWhnfTy`, and `Feijoa.Extract.extNormTy`) simulate the kernel's
weak-head normalizers (`Feijoa.Kernel.whnfTm`, `Feijoa.Kernel.whnfTy`) on the
dimension-free, Kan-free fragment (`d = 0`, `Φ = []`, `NoKanSig`/`NoKanTm`/`NoKanTy`)
whenever the kernel reaches a canonical head or `F2` skeleton (`Issue #15`).

Why this lives in `Feijoa.Bridge`:
- `Feijoa.Extract` imports no `Kernel` module (enforced by Gate `[5/7]` in `scripts/verify.sh`),
  so the two reducers are separate definitions.
- `Feijoa.Bridge` is a top-level DAG leaf that may import both `Kernel` and `Extract`
  without adding compile-time dependencies to the `feijoa` CLI or LSP binaries.
- Any reduction added to `whnfTm` or `whnfTy` on the Kan-free fragment without a matching
  reduction in `extWhnfTm` or `extWhnfTy` immediately breaks these theorems at compile time.

All theorems in this module stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Bridge

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Extract

/-! ## 1. Kan-Free Fragment & Canonical Head Predicates (`d = 0`) -/

/-- Canonical (non-neutral) universe type codes (excluding cubical `cGlue`). -/
def IsCodeTm {d n : Nat} : Tm d n → Prop
  | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _
  | .cList _ | .cS1 _ | .cSusp _ | .cTrunc _ | .cId _ _ _ | .cQuot _ _
  | .cPushout _ _ _ _ _ => True
  | _ => False

/-- Canonical (value / constructor / λ / pair / literal / universe-code) term heads. -/
def IsCanonTm {d n : Nat} : Tm d n → Prop
  | .tt | .true | .false | .zero | .natLit _ | .succ _
  | .inl _ | .inr _ | .lam _ _ | .pair _ _ | .plam _
  | .nil | .cons _ _
  | .base | .north | .south | .inTrunc _ | .idIn _ _ | .quotIn _
  | .inlP _ | .inrP _
  | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _
  | .cList _ | .cS1 _ | .cSusp _ | .cTrunc _ | .cId _ _ _ | .cQuot _ _
  | .cPushout _ _ _ _ _ => True
  | _ => False

/-- Canonical type heads (every type constructor except unevaluated `El` and `Glue`). -/
def IsCanonTy {d n : Nat} : Ty d n → Prop
  | .el _ | .glue _ _ _ _ => False
  | _ => True

/-- Terms in `Tm d n` free of Kan operations (`com`, `fhcom`, `coe*`), cubical face/Glue
    operations (`split`, `cGlue`, `glueTm`, `unglue`, `papp`), and HIT/`Id` eliminators.
    Covers the entire `F2` + `List` + universe-code fragment (including `emptyRec`, `natLit`,
    `lift`, and erased `PathP`/`Id` introductions). -/
def NoKanTm : {d n : Nat} → Tm d n → Prop
  | _, _, .var _ => True
  | _, _, .const _ _ => True
  | _, _, .emptyRec _ t => NoKanTm t
  | _, _, .tt | _, _, .true | _, _, .false | _, _, .zero | _, _, .natLit _ | _, _, .nil | _, _, .abort => True
  | _, _, .succ t | _, _, .inl t | _, _, .inr t => NoKanTm t
  | _, _, .boolRec _ s u0 u1 => NoKanTm s ∧ NoKanTm u0 ∧ NoKanTm u1
  | _, _, .natRec _ z step s => NoKanTm z ∧ NoKanTm step ∧ NoKanTm s
  | _, _, .sumRec _ u v s => NoKanTm u ∧ NoKanTm v ∧ NoKanTm s
  | _, _, .lam _ body => NoKanTm body
  | _, _, .app f u => NoKanTm f ∧ NoKanTm u
  | _, _, .pair a b => NoKanTm a ∧ NoKanTm b
  | _, _, .fst p | _, _, .snd p => NoKanTm p
  | _, _, .plam _ => True
  | _, _, .ann e _ => NoKanTm e
  | _, _, .cEmpty _ | _, _, .cUnit _ | _, _, .cBool _ | _, _, .cNat _ | _, _, .cU _ _ | _, _, .cS1 _ => True
  | _, _, .cSum a b | _, _, .cPi a b | _, _, .cSigma a b => NoKanTm a ∧ NoKanTm b
  | _, _, .cPathP _ a0 a1 => NoKanTm a0 ∧ NoKanTm a1
  | _, _, .lift a => NoKanTm a
  | _, _, .cons h t => NoKanTm h ∧ NoKanTm t
  | _, _, .listRec _ z c xs => NoKanTm z ∧ NoKanTm c ∧ NoKanTm xs
  | _, _, .cList a | _, _, .cSusp a | _, _, .cTrunc a => NoKanTm a
  | _, _, .base | _, _, .north | _, _, .south => True
  | _, _, .inTrunc a => NoKanTm a
  | _, _, .idIn _ p => NoKanTm p
  | _, _, .cId a a0 a1 => NoKanTm a ∧ NoKanTm a0 ∧ NoKanTm a1
  | _, _, .quotIn a => NoKanTm a
  | _, _, .cQuot a r => NoKanTm a ∧ NoKanTm r
  | _, _, .inlP a | _, _, .inrP a => NoKanTm a
  | _, _, .cPushout a b c f g => NoKanTm a ∧ NoKanTm b ∧ NoKanTm c ∧ NoKanTm f ∧ NoKanTm g
  | _, _, .papp _ _ | _, _, .split _ _ _ _ | _, _, .com _ _ _ _ _ _ | _, _, .fhcom _ _ _ _ _ _
  | _, _, .cGlue _ _ _ _ | _, _, .glueTm _ _ _ _ _ _ | _, _, .unglue _ _ _ _
  | _, _, .loop _ | _, _, .s1Rec _ _ _ _
  | _, _, .merid _ _ | _, _, .suspRec _ _ _ _ _
  | _, _, .squash _ _ _ | _, _, .truncRec _ _ _ _
  | _, _, .idRec _ _ _ _ _
  | _, _, .triDim1 _ _ _ _ _ | _, _, .quotTrunc _ _ _ _ _ _
  | _, _, .quotRec _ _ _ _ _ | _, _, .pushoutRec _ _ _ _ _
  | _, _, .coeHit _ _ _ _ => False

/-- Types in `Ty d n` free of `Glue` and containing only Kan-free `El` codes. -/
def NoKanTy : {d n : Nat} → Ty d n → Prop
  | _, _, .empty | _, _, .unit | _, _, .bool | _, _, .nat | _, _, .u _ | _, _, .s1
  | _, _, .pathP _ _ _ | _, _, .id _ _ _ => True
  | _, _, .sum A B | _, _, .pi A B | _, _, .sigma A B | _, _, .quot A B => NoKanTy A ∧ NoKanTy B
  | _, _, .list A | _, _, .susp A | _, _, .trunc A => NoKanTy A
  | _, _, .pushout A B C f g => NoKanTy A ∧ NoKanTy B ∧ NoKanTy C ∧ NoKanTm f ∧ NoKanTm g
  | _, _, .el a => NoKanTm a
  | _, _, .glue _ _ _ _ => False

/-- A global signature whose transparent `defDecl` bodies are Kan-free.
    Opaque definitions and axioms are never unfolded by either reducer. -/
def NoKanSig (S : Sig) : Prop :=
  ∀ c ty body u, S.lookup c = some ⟨ty, .defDecl body, u⟩ → NoKanTm body

theorem isF2Skeleton_noKanTy : ∀ {d n : Nat} (A : Ty d n), A.isF2Skeleton = true → NoKanTy A
  | _, _, .empty, _ | _, _, .unit, _ | _, _, .bool, _ | _, _, .nat, _
  | _, _, .pathP _ _ _, _ | _, _, .id _ _ _, _ => trivial
  | _, _, .sum A B, h => by
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at h
      exact ⟨isF2Skeleton_noKanTy A h.1, isF2Skeleton_noKanTy B h.2⟩
  | _, _, .pi A B, h => by
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at h
      exact ⟨isF2Skeleton_noKanTy A h.1, isF2Skeleton_noKanTy B h.2⟩
  | _, _, .sigma A B, h => by
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at h
      exact ⟨isF2Skeleton_noKanTy A h.1, isF2Skeleton_noKanTy B h.2⟩
  | _, _, .list A, h => isF2Skeleton_noKanTy A h
  | _, _, .u _, h | _, _, .el _, h | _, _, .glue _ _ _ _, h
  | _, _, .s1, h | _, _, .susp _, h | _, _, .trunc _, h | _, _, .quot _ _, h
  | _, _, .pushout _ _ _ _ _, h => by cases h

theorem isF2Skeleton_isCanonTy : ∀ {d n : Nat} {A : Ty d n}, A.isF2Skeleton = true → IsCanonTy A
  | _, _, .el _, h | _, _, .glue _ _ _ _, h => by cases h
  | _, _, .empty, _ | _, _, .unit, _ | _, _, .bool, _ | _, _, .nat, _
  | _, _, .sum _ _, _ | _, _, .pi _ _, _ | _, _, .sigma _ _, _
  | _, _, .pathP _ _ _, _ | _, _, .u _, _ | _, _, .list _, _
  | _, _, .s1, _ | _, _, .susp _, _ | _, _, .trunc _, _ | _, _, .id _ _ _, _ | _, _, .quot _ _, _
  | _, _, .pushout _ _ _ _ _, _ => trivial

/-! ## 2. Substitution & Renaming Closure of `NoKanTm` -/

private theorem noKanTm_lmap (f : Nat → Lvl) :
    ∀ {d n : Nat} (t : Tm d n), NoKanTm t → NoKanTm (t.lmap f)
  | _, _, .var _, _ | _, _, .const _ _, _ | _, _, .tt, _ | _, _, .true, _ | _, _, .false, _
  | _, _, .zero, _ | _, _, .natLit _, _ | _, _, .nil, _ | _, _, .abort, _
  | _, _, .plam _, _ | _, _, .cEmpty _, _ | _, _, .cUnit _, _ | _, _, .cBool _, _
  | _, _, .cNat _, _ | _, _, .cU _ _, _ | _, _, .cS1 _, _
  | _, _, .base, _ | _, _, .north, _ | _, _, .south, _ => trivial
  | _, _, .emptyRec _ t, h | _, _, .succ t, h | _, _, .inl t, h | _, _, .inr t, h
  | _, _, .lam _ t, h | _, _, .fst t, h | _, _, .snd t, h | _, _, .ann t _, h
  | _, _, .lift t, h | _, _, .cList t, h | _, _, .cSusp t, h | _, _, .cTrunc t, h
  | _, _, .inTrunc t, h | _, _, .idIn _ t, h | _, _, .quotIn t, h
  | _, _, .inlP t, h | _, _, .inrP t, h => noKanTm_lmap f t h
  | _, _, .app a b, h | _, _, .pair a b, h | _, _, .cons a b, h
  | _, _, .cSum a b, h | _, _, .cPi a b, h | _, _, .cSigma a b, h
  | _, _, .cPathP _ a b, h | _, _, .cQuot a b, h => ⟨noKanTm_lmap f a h.1, noKanTm_lmap f b h.2⟩
  | _, _, .boolRec _ a b c, h | _, _, .natRec _ a b c, h | _, _, .sumRec _ a b c, h
  | _, _, .listRec _ a b c, h | _, _, .cId a b c, h =>
      ⟨noKanTm_lmap f a h.1, noKanTm_lmap f b h.2.1, noKanTm_lmap f c h.2.2⟩
  | _, _, .cPushout a b c fn gn, h =>
      ⟨noKanTm_lmap f a h.1, noKanTm_lmap f b h.2.1, noKanTm_lmap f c h.2.2.1,
       noKanTm_lmap f fn h.2.2.2.1, noKanTm_lmap f gn h.2.2.2.2⟩
  | _, _, .papp _ _, h | _, _, .split _ _ _ _, h | _, _, .com _ _ _ _ _ _, h | _, _, .fhcom _ _ _ _ _ _, h
  | _, _, .cGlue _ _ _ _, h | _, _, .glueTm _ _ _ _ _ _, h | _, _, .unglue _ _ _ _, h
  | _, _, .loop _, h | _, _, .s1Rec _ _ _ _, h | _, _, .merid _ _, h | _, _, .suspRec _ _ _ _ _, h
  | _, _, .squash _ _ _, h | _, _, .truncRec _ _ _ _, h | _, _, .idRec _ _ _ _ _, h
  | _, _, .triDim1 _ _ _ _ _, h | _, _, .quotTrunc _ _ _ _ _ _, h
  | _, _, .quotRec _ _ _ _ _, h | _, _, .pushoutRec _ _ _ _ _, h
  | _, _, .coeHit _ _ _ _, h => False.elim h

private theorem noKanTm_tren :
    ∀ {d m n : Nat} (ρ : TRen m n) (t : Tm d n), NoKanTm t → NoKanTm (t.tren ρ)
  | _, _, _, _, .var _, _ | _, _, _, _, .const _ _, _ | _, _, _, _, .tt, _ | _, _, _, _, .true, _
  | _, _, _, _, .false, _ | _, _, _, _, .zero, _ | _, _, _, _, .natLit _, _ | _, _, _, _, .nil, _
  | _, _, _, _, .abort, _ | _, _, _, _, .plam _, _ | _, _, _, _, .cEmpty _, _ | _, _, _, _, .cUnit _, _
  | _, _, _, _, .cBool _, _ | _, _, _, _, .cNat _, _ | _, _, _, _, .cU _ _, _ | _, _, _, _, .cS1 _, _
  | _, _, _, _, .base, _ | _, _, _, _, .north, _ | _, _, _, _, .south, _ => trivial
  | _, _, _, ρ, .emptyRec _ t, h | _, _, _, ρ, .succ t, h | _, _, _, ρ, .inl t, h | _, _, _, ρ, .inr t, h
  | _, _, _, ρ, .fst t, h | _, _, _, ρ, .snd t, h | _, _, _, ρ, .ann t _, h
  | _, _, _, ρ, .lift t, h | _, _, _, ρ, .cList t, h | _, _, _, ρ, .cSusp t, h | _, _, _, ρ, .cTrunc t, h
  | _, _, _, ρ, .inTrunc t, h | _, _, _, ρ, .idIn _ t, h | _, _, _, ρ, .quotIn t, h
  | _, _, _, ρ, .inlP t, h | _, _, _, ρ, .inrP t, h => noKanTm_tren ρ t h
  | _, _, _, ρ, .lam _ t, h => noKanTm_tren ρ.lift t h
  | _, _, _, ρ, .app a b, h | _, _, _, ρ, .pair a b, h | _, _, _, ρ, .cons a b, h
  | _, _, _, ρ, .cSum a b, h | _, _, _, ρ, .cPathP _ a b, h =>
      ⟨noKanTm_tren ρ a h.1, noKanTm_tren ρ b h.2⟩
  | _, _, _, ρ, .cPi a b, h | _, _, _, ρ, .cSigma a b, h =>
      ⟨noKanTm_tren ρ a h.1, noKanTm_tren ρ.lift b h.2⟩
  | _, _, _, ρ, .cQuot a r, h =>
      ⟨noKanTm_tren ρ a h.1, noKanTm_tren (TRen.lift2 ρ) r h.2⟩
  | _, _, _, ρ, .boolRec _ a b c, h | _, _, _, ρ, .cId a b c, h =>
      ⟨noKanTm_tren ρ a h.1, noKanTm_tren ρ b h.2.1, noKanTm_tren ρ c h.2.2⟩
  | _, _, _, ρ, .cPushout a b c fn gn, h =>
      ⟨noKanTm_tren ρ a h.1, noKanTm_tren ρ b h.2.1, noKanTm_tren ρ c h.2.2.1,
       noKanTm_tren ρ fn h.2.2.2.1, noKanTm_tren ρ gn h.2.2.2.2⟩
  | _, _, _, ρ, .natRec _ z step s, h =>
      ⟨noKanTm_tren ρ z h.1, noKanTm_tren ρ.lift.lift step h.2.1, noKanTm_tren ρ s h.2.2⟩
  | _, _, _, ρ, .sumRec _ u v s, h =>
      ⟨noKanTm_tren ρ.lift u h.1, noKanTm_tren ρ.lift v h.2.1, noKanTm_tren ρ s h.2.2⟩
  | _, _, _, ρ, .listRec _ z c xs, h =>
      ⟨noKanTm_tren ρ z h.1, noKanTm_tren ρ.lift.lift.lift c h.2.1, noKanTm_tren ρ xs h.2.2⟩
  | _, _, _, _, .papp _ _, h | _, _, _, _, .split _ _ _ _, h | _, _, _, _, .com _ _ _ _ _ _, h
  | _, _, _, _, .fhcom _ _ _ _ _ _, h | _, _, _, _, .cGlue _ _ _ _, h | _, _, _, _, .glueTm _ _ _ _ _ _, h
  | _, _, _, _, .unglue _ _ _ _, h | _, _, _, _, .loop _, h | _, _, _, _, .s1Rec _ _ _ _, h
  | _, _, _, _, .merid _ _, h | _, _, _, _, .suspRec _ _ _ _ _, h
  | _, _, _, _, .squash _ _ _, h | _, _, _, _, .truncRec _ _ _ _, h
  | _, _, _, _, .idRec _ _ _ _ _, h
  | _, _, _, _, .triDim1 _ _ _ _ _, h | _, _, _, _, .quotTrunc _ _ _ _ _ _, h
  | _, _, _, _, .quotRec _ _ _ _ _, h | _, _, _, _, .pushoutRec _ _ _ _ _, h
  | _, _, _, _, .coeHit _ _ _ _, h => False.elim h

private theorem noKanTm_closedShiftFast {n : Nat} {t : Tm 0 0} (h : NoKanTm t) :
    NoKanTm (t.closedShiftFast (d := 0) (n := n)) := by
  rw [Tm.closedShiftFast_eq]
  have hd : (DSub.closed : DSub 0 0) = DSub.id := funext fun x => x.elim0
  simp only [Tm.closedShift, hd, Tm.dsubst_id]
  exact noKanTm_tren TRen.closed t h

private theorem tsub_lift_noKan {d m n : Nat} {γ : TSub d m n}
    (hγ : ∀ x, NoKanTm (γ x)) : ∀ x, NoKanTm (γ.lift x) := by
  intro x
  refine Fin.cases ?_ ?_ x
  · trivial
  · intro y
    exact noKanTm_tren TRen.shift (γ y) (hγ y)

private theorem noKanTm_tsubst :
    ∀ {d m n : Nat} {γ : TSub d m n} (_ : ∀ x, NoKanTm (γ x)) (t : Tm d n),
      NoKanTm t → NoKanTm (t.tsubst γ)
  | _, _, _, _, hγ, .var x, _ => hγ x
  | _, _, _, _, _, .const _ _, _ | _, _, _, _, _, .tt, _ | _, _, _, _, _, .true, _
  | _, _, _, _, _, .false, _ | _, _, _, _, _, .zero, _ | _, _, _, _, _, .natLit _, _
  | _, _, _, _, _, .nil, _ | _, _, _, _, _, .abort, _ | _, _, _, _, _, .plam _, _
  | _, _, _, _, _, .cEmpty _, _ | _, _, _, _, _, .cUnit _, _ | _, _, _, _, _, .cBool _, _
  | _, _, _, _, _, .cNat _, _ | _, _, _, _, _, .cU _ _, _ | _, _, _, _, _, .cS1 _, _
  | _, _, _, _, _, .base, _ | _, _, _, _, _, .north, _ | _, _, _, _, _, .south, _ => trivial
  | _, _, _, _, hγ, .emptyRec _ t, h | _, _, _, _, hγ, .succ t, h | _, _, _, _, hγ, .inl t, h
  | _, _, _, _, hγ, .inr t, h | _, _, _, _, hγ, .fst t, h | _, _, _, _, hγ, .snd t, h
  | _, _, _, _, hγ, .ann t _, h | _, _, _, _, hγ, .lift t, h | _, _, _, _, hγ, .cList t, h
  | _, _, _, _, hγ, .cSusp t, h | _, _, _, _, hγ, .cTrunc t, h | _, _, _, _, hγ, .inTrunc t, h
  | _, _, _, _, hγ, .idIn _ t, h | _, _, _, _, hγ, .quotIn t, h
  | _, _, _, _, hγ, .inlP t, h | _, _, _, _, hγ, .inrP t, h => noKanTm_tsubst hγ t h
  | _, _, _, _, hγ, .lam _ t, h => noKanTm_tsubst (tsub_lift_noKan hγ) t h
  | _, _, _, _, hγ, .app a b, h | _, _, _, _, hγ, .pair a b, h | _, _, _, _, hγ, .cons a b, h
  | _, _, _, _, hγ, .cSum a b, h | _, _, _, _, hγ, .cPathP _ a b, h =>
      ⟨noKanTm_tsubst hγ a h.1, noKanTm_tsubst hγ b h.2⟩
  | _, _, _, _, hγ, .cPi a b, h | _, _, _, _, hγ, .cSigma a b, h =>
      ⟨noKanTm_tsubst hγ a h.1, noKanTm_tsubst (tsub_lift_noKan hγ) b h.2⟩
  | _, _, _, _, hγ, .cQuot a r, h =>
      ⟨noKanTm_tsubst hγ a h.1, noKanTm_tsubst (tsub_lift_noKan (tsub_lift_noKan hγ)) r h.2⟩
  | _, _, _, _, hγ, .boolRec _ a b c, h | _, _, _, _, hγ, .cId a b c, h =>
      ⟨noKanTm_tsubst hγ a h.1, noKanTm_tsubst hγ b h.2.1, noKanTm_tsubst hγ c h.2.2⟩
  | _, _, _, _, hγ, .cPushout a b c fn gn, h =>
      ⟨noKanTm_tsubst hγ a h.1, noKanTm_tsubst hγ b h.2.1, noKanTm_tsubst hγ c h.2.2.1,
       noKanTm_tsubst hγ fn h.2.2.2.1, noKanTm_tsubst hγ gn h.2.2.2.2⟩
  | _, _, _, _, hγ, .natRec _ z step s, h =>
      ⟨noKanTm_tsubst hγ z h.1,
       noKanTm_tsubst (tsub_lift_noKan (tsub_lift_noKan hγ)) step h.2.1,
       noKanTm_tsubst hγ s h.2.2⟩
  | _, _, _, _, hγ, .sumRec _ u v s, h =>
      ⟨noKanTm_tsubst (tsub_lift_noKan hγ) u h.1,
       noKanTm_tsubst (tsub_lift_noKan hγ) v h.2.1,
       noKanTm_tsubst hγ s h.2.2⟩
  | _, _, _, _, hγ, .listRec _ z c xs, h =>
      ⟨noKanTm_tsubst hγ z h.1,
       noKanTm_tsubst (tsub_lift_noKan (tsub_lift_noKan (tsub_lift_noKan hγ))) c h.2.1,
       noKanTm_tsubst hγ xs h.2.2⟩
  | _, _, _, _, _, .papp _ _, h | _, _, _, _, _, .split _ _ _ _, h | _, _, _, _, _, .com _ _ _ _ _ _, h
  | _, _, _, _, _, .fhcom _ _ _ _ _ _, h | _, _, _, _, _, .cGlue _ _ _ _, h
  | _, _, _, _, _, .glueTm _ _ _ _ _ _, h | _, _, _, _, _, .unglue _ _ _ _, h
  | _, _, _, _, _, .loop _, h | _, _, _, _, _, .s1Rec _ _ _ _, h | _, _, _, _, _, .merid _ _, h
  | _, _, _, _, _, .suspRec _ _ _ _ _, h
  | _, _, _, _, _, .squash _ _ _, h | _, _, _, _, _, .truncRec _ _ _ _, h
  | _, _, _, _, _, .idRec _ _ _ _ _, h
  | _, _, _, _, _, .triDim1 _ _ _ _ _, h | _, _, _, _, _, .quotTrunc _ _ _ _ _ _, h
  | _, _, _, _, _, .quotRec _ _ _ _ _, h | _, _, _, _, _, .pushoutRec _ _ _ _ _, h
  | _, _, _, _, _, .coeHit _ _ _ _, h => False.elim h

private theorem noKanTm_tsubst1Fast {n : Nat} {t : Tm 0 (n + 1)} {u : Tm 0 n}
    (ht : NoKanTm t) (hu : NoKanTm u) : NoKanTm (t.tsubst1Fast u) := by
  rw [Tm.tsubst1Fast_eq]
  exact noKanTm_tsubst (fun x => Fin.cases hu (fun _ => trivial) x) t ht

private theorem noKanTm_tsubst2Fast {n : Nat} {t : Tm 0 (n + 2)} {u1 u0 : Tm 0 n}
    (ht : NoKanTm t) (h1 : NoKanTm u1) (h0 : NoKanTm u0) : NoKanTm (t.tsubst2Fast u1 u0) := by
  rw [Tm.tsubst2Fast_eq]
  exact noKanTm_tsubst (fun x => Fin.cases h0 (fun y => Fin.cases h1 (fun _ => trivial) y) x) t ht

private theorem noKanTm_tsubst3Fast {n : Nat} {t : Tm 0 (n + 3)} {u2 u1 u0 : Tm 0 n}
    (ht : NoKanTm t) (h2 : NoKanTm u2) (h1 : NoKanTm u1) (h0 : NoKanTm u0) :
    NoKanTm (t.tsubst3Fast u2 u1 u0) := by
  rw [Tm.tsubst3Fast_eq]
  exact noKanTm_tsubst (fun x =>
    Fin.cases h0 (fun y => Fin.cases h1 (fun z => Fin.cases h2 (fun _ => trivial) z) y) x) t ht

private theorem noKanTm_tsubst_spine {n k : Nat} {t : Tm 0 (n + k)} {args : Array (Tm 0 n)}
    (hlen : args.size = k) (ht : NoKanTm t) (hargs : ∀ i (hi : i < args.size), NoKanTm (args[i]'hi)) :
    NoKanTm (t.tsubstFast (.spine args hlen)) := by
  rw [Tm.tsubstFast_eq]
  refine noKanTm_tsubst (fun x => ?_) t ht
  simp only [FastTSub.toTSub, TSub.spine]
  split
  · exact hargs _ _
  · exact trivial

private theorem noKanTm_mkApps {n : Nat} :
    ∀ {head : Tm 0 n} {args : List (Tm 0 n)},
      NoKanTm head → (∀ a ∈ args, NoKanTm a) → NoKanTm (mkApps head args)
  | _, [], hh, _ => hh
  | head, u :: us, hh, ha =>
      noKanTm_mkApps (head := .app head u) (args := us)
        ⟨hh, ha u (List.mem_cons_self ..)⟩ (fun a hm => ha a (List.mem_cons_of_mem _ hm))

private theorem noKanTm_mkApps_inv {n : Nat} :
    ∀ {head : Tm 0 n} {args : List (Tm 0 n)},
      NoKanTm (mkApps head args) → NoKanTm head ∧ (∀ a ∈ args, NoKanTm a)
  | _, [], h => ⟨h, fun _ hm => nomatch hm⟩
  | head, u :: us, h => by
      obtain ⟨hApp, hus⟩ := noKanTm_mkApps_inv (head := .app head u) (args := us) h
      exact ⟨hApp.1, fun a hm => by
        cases hm with
        | head => exact hApp.2
        | tail _ ht => exact hus a ht⟩

private theorem peelApps_args_nonempty {d n : Nat} :
    ∀ (t : Tm d n) (acc : List (Tm d n)), acc ≠ [] → (peelApps t acc).2 ≠ []
  | .app f u, acc, _ => peelApps_args_nonempty f (u :: acc) (List.cons_ne_nil _ _)
  | .binOp .pair _ _, _, h | .binOp .cons _ _, _, h | .binOp .cSum _ _, _, h
  | .var _, _, h | .const _ _, _, h | .leaf _, _, h | .unOp _ _, _, h
  | .cBinder _ _ _, _, h | .dim1 _ _ _, _, h | .triDim1 _ _ _ _ _, _, h | .coeHit _ _ _ _, _, h
  | .emptyRec _ _, _, h | .boolRec _ _ _ _, _, h | .natRec _ _ _ _, _, h | .sumRec _ _ _ _, _, h
  | .lam _ _, _, h | .plam _, _, h | .split _ _ _ _, _, h | .com _ _ _ _ _ _, _, h | .fhcom _ _ _ _ _ _, _, h
  | .ann _ _, _, h | .cPathP _ _ _, _, h | .cGlue _ _ _ _, _, h | .glueTm _ _ _ _ _ _, _, h
  | .unglue _ _ _ _, _, h | .listRec _ _ _ _, _, h | .loop _, _, h | .s1Rec _ _ _ _, _, h
  | .suspRec _ _ _ _ _, _, h | .squash _ _ _, _, h | .truncRec _ _ _ _, _, h | .idIn _ _, _, h
  | .idRec _ _ _ _ _, _, h | .cId _ _ _, _, h | .quotTrunc _ _ _ _ _ _, _, h
  | .quotRec _ _ _ _ _, _, h | .cQuot _ _, _, h | .pushoutRec _ _ _ _ _, _, h
  | .cPushout _ _ _ _ _, _, h => h

private theorem not_isCanon_mkApps {n : Nat} :
    ∀ {head : Tm 0 n} {args : List (Tm 0 n)}, args ≠ [] → ¬ IsCanonTm (mkApps head args)
  | _, [], h => absurd rfl h
  | _, _ :: [], _ => fun hc => hc
  | head, u :: v :: vs, _ => not_isCanon_mkApps (head := .app head u) (args := v :: vs) (List.cons_ne_nil _ _)

private theorem noKanTm_betaSpineStep {n : Nat} :
    ∀ {k : Nat} (body : Tm 0 (n + k)) (acc : Array (Tm 0 n)) (hlen : acc.size = k)
      (args : List (Tm 0 n)) {red : Tm 0 n} {rem : List (Tm 0 n)},
      NoKanTm body → (∀ i (hi : i < acc.size), NoKanTm (acc[i]'hi)) →
      (∀ a ∈ args, NoKanTm a) →
      betaSpineStep body acc hlen args = some (red, rem) →
      NoKanTm (mkApps red rem)
  | k, body, acc, hlen, [], red, rem, hbody, hacc, _, hstep => by
      simp only [betaSpineStep] at hstep
      cases k with
      | zero => cases hstep
      | succ k' =>
          injection hstep with hpair; injection hpair with hred hrem
          subst hred; subst hrem
          exact noKanTm_tsubst_spine hlen hbody hacc
  | k, body, acc, hlen, u :: us, red, rem, hbody, hacc, hargs, hstep => by
      simp only [betaSpineStep] at hstep
      split at hstep
      · next A b =>
          have hacc' : ∀ i (hi : i < (acc.push u).size), NoKanTm ((acc.push u)[i]'hi) := by
            intro i hi
            by_cases hlt : i < acc.size
            · rw [Array.getElem_push_lt hlt]; exact hacc i hlt
            · have heq : i = acc.size := by simp at hi; omega
              subst heq; rw [Array.getElem_push_eq]; exact hargs u (List.mem_cons_self ..)
          exact noKanTm_betaSpineStep (k := k + 1) b (acc.push u) (by simp [hlen]) us
            hbody hacc' (fun a hm => hargs a (List.mem_cons_of_mem _ hm)) hstep
      · cases k with
        | zero => cases hstep
        | succ k' =>
            injection hstep with hpair; injection hpair with hred hrem
            subst hred; subst hrem
            exact noKanTm_mkApps (noKanTm_tsubst_spine hlen hbody hacc) hargs

private theorem betaSpineStep_none_not_lam {d n : Nat} {head : Tm d n} {args : List (Tm d n)}
    (hne : args ≠ []) (hnone : betaSpineStep head #[] rfl args = none) :
    ∀ A b, head ≠ .lam A b := by
  intro A b heq
  subst heq
  cases args with
  | nil => exact absurd rfl hne
  | cons u us =>
      simp only [betaSpineStep] at hnone
      -- After peeling >= 1 lambda (k = 1), betaSpineStep always returns `some`!
      have : ∀ {k : Nat} (body : Tm d (n + (k + 1))) (acc : Array (Tm d n)) (hlen : acc.size = k + 1)
          (rem : List (Tm d n)), betaSpineStep body acc hlen rem ≠ none := by
        intro k body acc hlen rem
        induction rem generalizing k body acc with
        | nil => simp [betaSpineStep]
        | cons v vs ih =>
            simp only [betaSpineStep]
            split
            · exact ih (k := k + 1) _ (acc.push v) (by simp [hlen])
            · simp
      exact this b (#[].push u) rfl us hnone

/-! ## 3. Closure of `NoKanTm`, `NoKanTy`, and Weak-Head Output Structure -/

/-- CheckOutcome.bind helper: if `m.bind f = .ok v`, then `m = .ok a` and `f a = .ok v`. -/
private theorem bind_ok {α β : Type} {m : CheckOutcome α} {f : α → CheckOutcome β} {v : β}
    (h : m.bind f = .ok v) : ∃ a, m = .ok a ∧ f a = .ok v := by
  cases m with
  | ok a => exact ⟨a, rfl, h⟩
  | error _ => cases h
  | outOfFuel _ => cases h

/-- Weak-head normal forms produced by `whnfTm` on the Kan-free fragment.
    Used only to show that a stuck `.lift a'` output from `whnfTm` can never decode
    via `whnfTy` to a canonical type head. -/
private inductive WhnfVal (S : Sig) {n : Nat} : Tm 0 n → Prop where
  | canon {t} : IsCanonTm t → WhnfVal S t
  | var (i) : WhnfVal S (.var i)
  | abort : WhnfVal S .abort
  | const {c ls} :
      (∀ ty body u, S.lookup c = some ⟨ty, .defDecl body, u⟩ → ls.length ≠ u) →
      WhnfVal S (.const c ls)
  | emptyRec {C s} : WhnfVal S (.emptyRec C s)
  | app {f u} : WhnfVal S f → (∀ A b, f ≠ .lam A b) → WhnfVal S (.app f u)
  | fst {p} : WhnfVal S p → (∀ a b, p ≠ .pair a b) → WhnfVal S (.fst p)
  | snd {p} : WhnfVal S p → (∀ a b, p ≠ .pair a b) → WhnfVal S (.snd p)
  | boolRec {C s u0 u1} : WhnfVal S s → s ≠ .true → s ≠ .false → WhnfVal S (.boolRec C s u0 u1)
  | natRec {C z step s} :
      WhnfVal S s → s ≠ .zero → (∀ k, s ≠ .succ k) → (∀ k, s ≠ .natLit k) →
      WhnfVal S (.natRec C z step s)
  | sumRec {C u v s} :
      WhnfVal S s → (∀ a, s ≠ .inl a) → (∀ b, s ≠ .inr b) → WhnfVal S (.sumRec C u v s)
  | listRec {C z c xs} :
      WhnfVal S xs → xs ≠ .nil → (∀ h t, xs ≠ .cons h t) → WhnfVal S (.listRec C z c xs)
  | lift {a} : WhnfVal S a → ¬ IsCodeTm a → WhnfVal S (.lift a)

/-- Equality modulo the scrutinee of `emptyRec` (the sole Kan-free difference when `whnfTm`
    re-evaluates an already weak-head normal term). -/
private inductive EqModEmpty {n : Nat} : Tm 0 n → Tm 0 n → Prop where
  | refl {t} : EqModEmpty t t
  | emptyRec {C s1 s2} : EqModEmpty (.emptyRec C s1) (.emptyRec C s2)
  | app {f1 f2 u} : EqModEmpty f1 f2 → EqModEmpty (.app f1 u) (.app f2 u)
  | fst {p1 p2} : EqModEmpty p1 p2 → EqModEmpty (.fst p1) (.fst p2)
  | snd {p1 p2} : EqModEmpty p1 p2 → EqModEmpty (.snd p1) (.snd p2)
  | boolRec {C s1 s2 u0 u1} : EqModEmpty s1 s2 → EqModEmpty (.boolRec C s1 u0 u1) (.boolRec C s2 u0 u1)
  | natRec {C z step s1 s2} : EqModEmpty s1 s2 → EqModEmpty (.natRec C z step s1) (.natRec C z step s2)
  | sumRec {C u v s1 s2} : EqModEmpty s1 s2 → EqModEmpty (.sumRec C u v s1) (.sumRec C u v s2)
  | listRec {C z c xs1 xs2} : EqModEmpty xs1 xs2 → EqModEmpty (.listRec C z c xs1) (.listRec C z c xs2)
  | lift {a1 a2} : EqModEmpty a1 a2 → EqModEmpty (.lift a1) (.lift a2)

private theorem eqModEmpty_isCode_iff {n : Nat} {a b : Tm 0 n} (h : EqModEmpty a b) :
    IsCodeTm a ↔ IsCodeTm b := by
  cases h <;> exact Iff.rfl

private theorem whnfVal_mkApps {S : Sig} {n : Nat} :
    ∀ {head : Tm 0 n} {args : List (Tm 0 n)},
      WhnfVal S head → (args ≠ [] → ∀ A b, head ≠ .lam A b) → WhnfVal S (mkApps head args)
  | _, [], hv, _ => hv
  | head, u :: us, hv, hne =>
      whnfVal_mkApps (head := .app head u) (args := us)
        (.app hv (hne (List.cons_ne_nil _ _)))
        (fun _ _ _ h => by cases h)

private theorem whnfVal_mkApps_inv {S : Sig} {n : Nat} :
    ∀ {head : Tm 0 n} {args : List (Tm 0 n)},
      WhnfVal S (mkApps head args) → args ≠ [] →
      WhnfVal S head ∧ (∀ A b, head ≠ .lam A b)
  | _, [], _, hne => absurd rfl hne
  | head, u :: us, hv, _ => by
      cases us with
      | nil =>
          cases hv with
          | canon hc => exact False.elim hc
          | app hvf hnl => exact ⟨hvf, hnl⟩
      | cons v vs =>
          obtain ⟨hvApp, _⟩ := whnfVal_mkApps_inv (head := .app head u) (args := v :: vs) hv (List.cons_ne_nil _ _)
          cases hvApp with
          | canon hc => exact False.elim hc
          | app hvf hnl => exact ⟨hvf, hnl⟩

private theorem eqModEmpty_mkApps {n : Nat} :
    ∀ {h1 h2 : Tm 0 n} {args : List (Tm 0 n)},
      EqModEmpty h1 h2 → EqModEmpty (mkApps h1 args) (mkApps h2 args)
  | _, _, [], heq => heq
  | h1, h2, u :: us, heq => eqModEmpty_mkApps (h1 := .app h1 u) (h2 := .app h2 u) (args := us) (.app heq)

private theorem betaSpineStep_of_not_lam {d n : Nat} {head : Tm d n} {args : List (Tm d n)}
    (hnl : ∀ A b, head ≠ .lam A b) : betaSpineStep head #[] rfl args = none := by
  cases args with
  | nil => rfl
  | cons u us =>
      simp only [betaSpineStep]
      split
      · next A b => exact False.elim (hnl A b rfl)
      · rfl

variable [cmp : GlueCmp]

private theorem whnfTm_noKan_and_val :
    ∀ (fuel : Nat) {S : Sig} {n : Nat} {Γ : Ctx 0 n} {t v : Tm 0 n},
      NoKanSig S → NoKanTm t → whnfTm fuel true S [] Γ t = .ok v →
      NoKanTm v ∧ WhnfVal S v
  | 0, _, _, _, _, _, _, _, hw => by cases hw
  | fuel + 1, S, n, Γ, t, v, hS, ht, hw => by
      cases t with
      | const c ls =>
          simp only [whnfTm, ↓reduceIte] at hw
          cases hlu : S.lookup c with
          | none =>
              simp only [hlu, CheckOutcome.ok.injEq] at hw
              subst hw
              refine ⟨trivial, .const fun ty body u h => by rw [hlu] at h; cases h⟩
          | some d =>
              rcases d with ⟨ty, dk, u⟩
              cases dk with
              | defDecl body =>
                  simp only [hlu] at hw
                  by_cases hlen : ls.length = u
                  · simp only [hlen, ↓reduceIte] at hw
                    have hbody := hS c ty body u hlu
                    exact whnfTm_noKan_and_val fuel hS
                      (noKanTm_closedShiftFast (noKanTm_lmap _ body hbody)) hw
                  · simp only [hlen, ↓reduceIte, CheckOutcome.ok.injEq] at hw
                    subst hw
                    refine ⟨trivial, .const fun ty' body' u' h => by
                      rw [hlu] at h; cases h; exact hlen⟩
              | opaqueDecl _ =>
                  simp only [hlu, CheckOutcome.ok.injEq] at hw
                  subst hw
                  refine ⟨trivial, .const fun ty' body' u' h => by rw [hlu] at h; cases h⟩
              | axiomDecl =>
                  simp only [hlu, CheckOutcome.ok.injEq] at hw
                  subst hw
                  refine ⟨trivial, .const fun ty' body' u' h => by rw [hlu] at h; cases h⟩
      | ann e _ =>
          simp only [whnfTm] at hw
          exact whnfTm_noKan_and_val fuel hS (t := e) ht hw
      | binOp op a b =>
          cases op with
          | app =>
              simp only [whnfTm] at hw
              obtain ⟨head', hhd', h1⟩ := bind_ok hw
              have hEqApp : mkApps (peelApps a [b]).1 (peelApps a [b]).2 = .app a b :=
                mkApps_peelApps a [b]
              have htMk : NoKanTm (mkApps (peelApps a [b]).1 (peelApps a [b]).2) := by
                rw [hEqApp]; exact ht
              obtain ⟨hnhd, hnargs⟩ := noKanTm_mkApps_inv htMk
              obtain ⟨hnhd', hvhd'⟩ := whnfTm_noKan_and_val fuel hS hnhd hhd'
              cases hsp : betaSpineStep head' #[] rfl (peelApps a [b]).2 with
              | some p =>
                  rcases p with ⟨reduced, rem⟩
                  rw [hsp] at h1
                  have hnRed := noKanTm_betaSpineStep (k := 0) head' #[] rfl (peelApps a [b]).2
                    hnhd' (fun _ hi => nomatch hi) hnargs hsp
                  exact whnfTm_noKan_and_val fuel hS hnRed h1
              | none =>
                  rw [hsp] at h1; cases h1
                  have hneArgs := peelApps_args_nonempty a [b] (List.cons_ne_nil _ _)
                  have hnl := betaSpineStep_none_not_lam hneArgs hsp
                  exact ⟨noKanTm_mkApps hnhd' hnargs, whnfVal_mkApps hvhd' (fun _ => hnl)⟩
          | pair | cSum | cons =>
              cases hw; exact ⟨ht, .canon trivial⟩
      | unOp op a =>
          cases op with
          | fst =>
              simp only [whnfTm] at hw
              obtain ⟨p', hp', h1⟩ := bind_ok hw
              obtain ⟨hnp', hvp'⟩ := whnfTm_noKan_and_val fuel hS (t := a) ht hp'
              split at h1
              · exact whnfTm_noKan_and_val fuel hS hnp'.1 h1
              · cases h1
                rename_i hne
                exact ⟨hnp', .fst hvp' (fun x y h => hne x y h)⟩
          | snd =>
              simp only [whnfTm] at hw
              obtain ⟨p', hp', h1⟩ := bind_ok hw
              obtain ⟨hnp', hvp'⟩ := whnfTm_noKan_and_val fuel hS (t := a) ht hp'
              split at h1
              · exact whnfTm_noKan_and_val fuel hS hnp'.2 h1
              · cases h1
                rename_i hne
                exact ⟨hnp', .snd hvp' (fun x y h => hne x y h)⟩
          | lift =>
              simp only [whnfTm] at hw
              obtain ⟨a', ha', h1⟩ := bind_ok hw
              obtain ⟨hna', hva'⟩ := whnfTm_noKan_and_val fuel hS (t := a) ht ha'
              split at h1
              · cases h1; exact ⟨trivial, .canon trivial⟩
              · cases h1; exact ⟨trivial, .canon trivial⟩
              · cases h1; exact ⟨trivial, .canon trivial⟩
              · cases h1; exact ⟨trivial, .canon trivial⟩
              · cases h1; exact ⟨trivial, .canon trivial⟩
              · cases h1; exact ⟨⟨hna'.1, hna'.2⟩, .canon trivial⟩
              · cases h1; exact ⟨⟨hna'.1, hna'.2⟩, .canon trivial⟩
              · cases h1; exact ⟨⟨hna'.1, hna'.2⟩, .canon trivial⟩
              · cases h1; exact ⟨⟨hna'.1, hna'.2⟩, .canon trivial⟩
              · exact False.elim hna'
              · cases h1; exact ⟨hna', .canon trivial⟩
              · cases h1; exact ⟨trivial, .canon trivial⟩
              · cases h1; exact ⟨hna', .canon trivial⟩
              · cases h1; exact ⟨hna', .canon trivial⟩
              · cases h1; exact ⟨⟨hna'.1, hna'.2.1, hna'.2.2⟩, .canon trivial⟩
              · cases h1; exact ⟨⟨hna'.1, hna'.2⟩, .canon trivial⟩
              · cases h1; exact ⟨⟨hna'.1, hna'.2.1, hna'.2.2.1, hna'.2.2.2.1, hna'.2.2.2.2⟩, .canon trivial⟩
              · cases h1
                rename_i hne1 hne2 hne3 hne4 hne5 hne6 hne7 hne8 hne9 hne10 hne11 hne12 hne13 hne14 hne15 hne16 hne17
                refine ⟨hna', .lift hva' fun hc => ?_⟩
                cases a' with
                | leaf lk => cases lk with
                  | cEmpty l => exact hne1 l rfl
                  | cUnit l => exact hne2 l rfl
                  | cBool l => exact hne3 l rfl
                  | cNat l => exact hne4 l rfl
                  | cU l j => exact hne5 l j rfl
                  | cS1 l => exact hne12 l rfl
                  | _ => exact hc
                | binOp bop x y => cases bop with
                  | cSum => exact hne6 x y rfl
                  | _ => exact hc
                | cBinder bk x y => cases bk with
                  | pi => exact hne7 x y rfl
                  | sigma => exact hne8 x y rfl
                | cPathP A x0 x1 => exact hne9 A x0 x1 rfl
                | unOp uop x => cases uop with
                  | cList => exact hne11 x rfl
                  | cSusp => exact hne13 x rfl
                  | cTrunc => exact hne14 x rfl
                  | _ => exact hc
                | cId A x0 x1 => exact hne15 A x0 x1 rfl
                | cQuot x y => exact hne16 x y rfl
                | cPushout a b c fn gn => exact hne17 a b c fn gn rfl
                | _ => exact hc
          | succ | inl | inr | cList | cSusp | inTrunc | cTrunc | quotIn | inlP | inrP =>
              cases hw; exact ⟨ht, .canon trivial⟩
      | emptyRec C s =>
          simp only [whnfTm] at hw
          obtain ⟨s', hs', h1⟩ := bind_ok hw
          obtain ⟨hns', _⟩ := whnfTm_noKan_and_val fuel hS (t := s) ht hs'
          cases h1
          exact ⟨hns', .emptyRec⟩
      | boolRec C s u0 u1 =>
          simp only [whnfTm] at hw
          obtain ⟨s', hs', h1⟩ := bind_ok hw
          obtain ⟨hns', hvs'⟩ := whnfTm_noKan_and_val fuel hS ht.1 hs'
          split at h1
          · exact whnfTm_noKan_and_val fuel hS ht.2.1 h1
          · exact whnfTm_noKan_and_val fuel hS ht.2.2 h1
          · cases h1
            rename_i hnt hnf
            exact ⟨⟨hns', ht.2.1, ht.2.2⟩, .boolRec hvs' hnt hnf⟩
      | natRec C z step s =>
          simp only [whnfTm] at hw
          obtain ⟨s', hs', h1⟩ := bind_ok hw
          obtain ⟨hns', hvs'⟩ := whnfTm_noKan_and_val fuel hS ht.2.2 hs'
          cases s' with
          | leaf lk =>
              cases lk with
              | zero => exact whnfTm_noKan_and_val fuel hS ht.1 h1
              | natLit k =>
                  cases k with
                  | zero => exact whnfTm_noKan_and_val fuel hS ht.1 h1
                  | succ k' =>
                      have hlit : NoKanTm (.natLit k' : Tm 0 n) := trivial
                      have hrec : NoKanTm (.natRec C z step (.natLit k')) := ⟨ht.1, ht.2.1, hlit⟩
                      exact whnfTm_noKan_and_val fuel hS (noKanTm_tsubst2Fast ht.2.1 hlit hrec) h1
              | _ =>
                  cases h1
                  exact ⟨⟨ht.1, ht.2.1, hns'⟩,
                    .natRec hvs' (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)⟩
          | unOp uop k =>
              cases uop with
              | succ =>
                  have hnk : NoKanTm k := hns'
                  have hrec : NoKanTm (.natRec C z step k) := ⟨ht.1, ht.2.1, hnk⟩
                  exact whnfTm_noKan_and_val fuel hS (noKanTm_tsubst2Fast ht.2.1 hnk hrec) h1
              | _ =>
                  cases h1
                  exact ⟨⟨ht.1, ht.2.1, hns'⟩,
                    .natRec hvs' (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)⟩
          | _ =>
              cases h1
              exact ⟨⟨ht.1, ht.2.1, hns'⟩,
                .natRec hvs' (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)⟩
      | sumRec C u v' s =>
          simp only [whnfTm] at hw
          obtain ⟨s', hs', h1⟩ := bind_ok hw
          obtain ⟨hns', hvs'⟩ := whnfTm_noKan_and_val fuel hS ht.2.2 hs'
          split at h1
          · rename_i a
            have hna : NoKanTm a := hns'
            exact whnfTm_noKan_and_val fuel hS (noKanTm_tsubst1Fast ht.1 hna) h1
          · rename_i b
            have hnb : NoKanTm b := hns'
            exact whnfTm_noKan_and_val fuel hS (noKanTm_tsubst1Fast ht.2.1 hnb) h1
          · cases h1
            rename_i hnl hnr
            exact ⟨⟨ht.1, ht.2.1, hns'⟩,
              .sumRec hvs' (fun a h => hnl a h) (fun b h => hnr b h)⟩
      | listRec C z c xs =>
          simp only [whnfTm] at hw
          obtain ⟨xs', hxs', h1⟩ := bind_ok hw
          obtain ⟨hnxs', hvxs'⟩ := whnfTm_noKan_and_val fuel hS ht.2.2 hxs'
          split at h1
          · exact whnfTm_noKan_and_val fuel hS ht.1 h1
          · rename_i hd tl
            have hrec : NoKanTm (.listRec C z c tl) := ⟨ht.1, ht.2.1, hnxs'.2⟩
            exact whnfTm_noKan_and_val fuel hS
              (noKanTm_tsubst3Fast ht.2.1 hnxs'.1 hnxs'.2 hrec) h1
          · cases h1
            rename_i hnn hnc
            exact ⟨⟨ht.1, ht.2.1, hnxs'⟩,
              .listRec hvxs' hnn (fun h t he => hnc h t he)⟩
      | var i => cases hw; exact ⟨trivial, .var i⟩
      | leaf lk =>
          cases lk with
          | abort => cases hw; exact ⟨trivial, .abort⟩
          | _ => cases hw; exact ⟨ht, .canon trivial⟩
      | cBinder bk _ _ =>
          cases bk <;> (cases hw; exact ⟨ht, .canon trivial⟩)
      | lam _ _ | plam _ | idIn _ _ | cPathP _ _ _ | cId _ _ _ | cQuot _ _ | cPushout _ _ _ _ _ =>
          cases hw; exact ⟨ht, .canon trivial⟩
      | dim1 op _ _ => cases op <;> exact False.elim ht
      | triDim1 op _ _ _ _ => cases op <;> exact False.elim ht
      | coeHit _ _ _ _ => exact False.elim ht
      | split _ _ _ _ | com _ _ _ _ _ _ | fhcom _ _ _ _ _ _
      | cGlue _ _ _ _ | glueTm _ _ _ _ _ _ | unglue _ _ _ _
      | loop _ | s1Rec _ _ _ _ | suspRec _ _ _ _ _
      | squash _ _ _ | truncRec _ _ _ _
      | idRec _ _ _ _ _
      | quotTrunc _ _ _ _ _ _ | quotRec _ _ _ _ _ | pushoutRec _ _ _ _ _ => exact False.elim ht

private theorem whnfTm_of_whnfVal :
    ∀ (fuel : Nat) {S : Sig} {n : Nat} {Γ : Ctx 0 n} {v v' : Tm 0 n},
      WhnfVal S v → whnfTm fuel true S [] Γ v = .ok v' →
      WhnfVal S v' ∧ EqModEmpty v v'
  | 0, _, _, _, _, _, _, hw => by cases hw
  | fuel + 1, S, _, Γ, v, v', hv, hw => by
      cases hv with
      | canon hc =>
          cases v with
          | leaf lk => cases lk <;> first | exact False.elim hc | (cases hw; exact ⟨.canon trivial, .refl⟩)
          | unOp op _ => cases op <;> first | exact False.elim hc | (cases hw; exact ⟨.canon trivial, .refl⟩)
          | binOp op _ _ => cases op <;> first | exact False.elim hc | (cases hw; exact ⟨.canon trivial, .refl⟩)
          | cBinder bk _ _ => cases bk <;> (cases hw; exact ⟨.canon trivial, .refl⟩)
          | dim1 op _ _ => cases op <;> exact False.elim hc
          | triDim1 op _ _ _ _ => cases op <;> exact False.elim hc
          | coeHit _ _ _ _ => exact False.elim hc
          | _ => first | exact False.elim hc | (cases hw; exact ⟨.canon trivial, .refl⟩)
      | var i => cases hw; exact ⟨.var i, .refl⟩
      | abort => cases hw; exact ⟨.abort, .refl⟩
      | @const c ls hnot =>
          simp only [whnfTm, ↓reduceIte] at hw
          cases hlu : S.lookup c with
          | none =>
              simp only [hlu, CheckOutcome.ok.injEq] at hw
              subst hw; exact ⟨.const hnot, .refl⟩
          | some d =>
              rcases d with ⟨ty, dk, u⟩
              cases dk with
              | defDecl body =>
                  have hne := hnot ty body u hlu
                  simp only [hlu, hne, ↓reduceIte, CheckOutcome.ok.injEq] at hw
                  subst hw; exact ⟨.const hnot, .refl⟩
              | opaqueDecl _ =>
                  simp only [hlu, CheckOutcome.ok.injEq] at hw
                  subst hw; exact ⟨.const hnot, .refl⟩
              | axiomDecl =>
                  simp only [hlu, CheckOutcome.ok.injEq] at hw
                  subst hw; exact ⟨.const hnot, .refl⟩
      | emptyRec =>
          simp only [whnfTm] at hw
          obtain ⟨s', _, h1⟩ := bind_ok hw
          cases h1
          exact ⟨.emptyRec, .emptyRec⟩
      | @app f u hvf hne =>
          simp only [whnfTm] at hw
          obtain ⟨head', hhd', h1⟩ := bind_ok hw
          have hEqApp : mkApps (peelApps f [u]).1 (peelApps f [u]).2 = .app f u :=
            mkApps_peelApps f [u]
          have hvMk : WhnfVal S (mkApps (peelApps f [u]).1 (peelApps f [u]).2) := by
            rw [hEqApp]; exact .app hvf hne
          have hneArgs := peelApps_args_nonempty f [u] (List.cons_ne_nil _ _)
          obtain ⟨hvhd, hnl⟩ := whnfVal_mkApps_inv hvMk hneArgs
          obtain ⟨hvhd', heq⟩ := whnfTm_of_whnfVal fuel hvhd hhd'
          have hnl' : ∀ A b, head' ≠ .lam A b := fun A b h => by
            subst h
            generalize (peelApps f [u]).1 = hd at hnl heq
            cases heq; exact hnl A b rfl
          rw [betaSpineStep_of_not_lam hnl'] at h1
          cases h1
          rw [← hEqApp]
          exact ⟨whnfVal_mkApps hvhd' (fun _ => hnl'), eqModEmpty_mkApps heq⟩
      | @fst p hvp hne =>
          simp only [whnfTm] at hw
          obtain ⟨p', hp', h1⟩ := bind_ok hw
          obtain ⟨hvp', heq⟩ := whnfTm_of_whnfVal fuel hvp hp'
          have hne' : ∀ a b, p' ≠ .pair a b := fun a b h => by
            subst h; cases heq; exact hne a b rfl
          split at h1
          · exact absurd rfl (hne' _ _)
          · cases h1
            exact ⟨.fst hvp' hne', .fst heq⟩
      | @snd p hvp hne =>
          simp only [whnfTm] at hw
          obtain ⟨p', hp', h1⟩ := bind_ok hw
          obtain ⟨hvp', heq⟩ := whnfTm_of_whnfVal fuel hvp hp'
          have hne' : ∀ a b, p' ≠ .pair a b := fun a b h => by
            subst h; cases heq; exact hne a b rfl
          split at h1
          · exact absurd rfl (hne' _ _)
          · cases h1
            exact ⟨.snd hvp' hne', .snd heq⟩
      | @boolRec C s u0 u1 hvs hnt hnf =>
          simp only [whnfTm] at hw
          obtain ⟨s', hs', h1⟩ := bind_ok hw
          obtain ⟨hvs', heq⟩ := whnfTm_of_whnfVal fuel hvs hs'
          have hnt' : s' ≠ .true := fun h => by subst h; cases heq; exact hnt rfl
          have hnf' : s' ≠ .false := fun h => by subst h; cases heq; exact hnf rfl
          split at h1
          · exact absurd rfl hnt'
          · exact absurd rfl hnf'
          · cases h1
            exact ⟨.boolRec hvs' hnt' hnf', .boolRec heq⟩
      | @natRec C z step s hvs hnz hns hnl =>
          simp only [whnfTm] at hw
          obtain ⟨s', hs', h1⟩ := bind_ok hw
          obtain ⟨hvs', heq⟩ := whnfTm_of_whnfVal fuel hvs hs'
          have hnz' : s' ≠ .zero := fun h => by subst h; cases heq; exact hnz rfl
          have hns' : ∀ k, s' ≠ .succ k := fun k h => by subst h; cases heq; exact hns k rfl
          have hnl' : ∀ k, s' ≠ .natLit k := fun k h => by subst h; cases heq; exact hnl k rfl
          cases s' with
          | leaf lk =>
              cases lk with
              | zero => exact absurd rfl hnz'
              | natLit k => exact absurd rfl (hnl' k)
              | _ => cases h1; exact ⟨.natRec hvs' hnz' hns' hnl', .natRec heq⟩
          | unOp uop k =>
              cases uop with
              | succ => exact absurd rfl (hns' k)
              | _ => cases h1; exact ⟨.natRec hvs' hnz' hns' hnl', .natRec heq⟩
          | _ =>
              cases h1
              exact ⟨.natRec hvs' hnz' hns' hnl', .natRec heq⟩
      | @sumRec C u v0 s hvs hnl hnr =>
          simp only [whnfTm] at hw
          obtain ⟨s', hs', h1⟩ := bind_ok hw
          obtain ⟨hvs', heq⟩ := whnfTm_of_whnfVal fuel hvs hs'
          have hnl' : ∀ a, s' ≠ .inl a := fun a h => by subst h; cases heq; exact hnl a rfl
          have hnr' : ∀ b, s' ≠ .inr b := fun b h => by subst h; cases heq; exact hnr b rfl
          split at h1
          · exact absurd rfl (hnl' _)
          · exact absurd rfl (hnr' _)
          · cases h1
            exact ⟨.sumRec hvs' hnl' hnr', .sumRec heq⟩
      | @listRec C z c xs hvx hnn hnc =>
          simp only [whnfTm] at hw
          obtain ⟨xs', hxs', h1⟩ := bind_ok hw
          obtain ⟨hvx', heq⟩ := whnfTm_of_whnfVal fuel hvx hxs'
          have hnn' : xs' ≠ .nil := fun h => by subst h; cases heq; exact hnn rfl
          have hnc' : ∀ h t, xs' ≠ .cons h t := fun h t he => by subst he; cases heq; exact hnc h t rfl
          split at h1
          · exact absurd rfl hnn'
          · exact absurd rfl (hnc' _ _)
          · cases h1
            exact ⟨.listRec hvx' hnn' hnc', .listRec heq⟩
      | @lift a hva hnc =>
          simp only [whnfTm] at hw
          obtain ⟨a', ha', h1⟩ := bind_ok hw
          obtain ⟨hva', heq⟩ := whnfTm_of_whnfVal fuel hva ha'
          have hnc' : ¬ IsCodeTm a' := fun hc => hnc ((eqModEmpty_isCode_iff heq).mpr hc)
          have hng' : ∀ φ u e b, a' ≠ .cGlue φ u e b := fun φ u e b h => by
            subst h; cases hva' with | canon hc => exact hc
          split at h1
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd rfl (hng' _ _ _ _)
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · exact absurd trivial hnc'
          · cases h1
            exact ⟨.lift hva' hnc', .lift heq⟩

private theorem whnfTy_el_not_canon_of_whnfVal :
    ∀ (fuel : Nat) {S : Sig} {n : Nat} {Γ : Ctx 0 n} {a : Tm 0 n} {B : Ty 0 n},
      WhnfVal S a → ¬ IsCodeTm a → whnfTy fuel S [] Γ (.el a) = .ok B → ¬ IsCanonTy B
  | 0, _, _, _, _, _, _, _, hw => by cases hw
  | fuel + 1, S, _, Γ, a, B, hva, hnc, hw => by
      simp only [whnfTy] at hw
      obtain ⟨a', ha', h1⟩ := bind_ok hw
      obtain ⟨hva', heq⟩ := whnfTm_of_whnfVal fuel hva ha'
      have hnc' : ¬ IsCodeTm a' := fun hc => hnc ((eqModEmpty_isCode_iff heq).mpr hc)
      split at h1
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · cases hva' with | canon hc => exact False.elim hc
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · exact absurd trivial hnc'
      · cases hva' with
        | canon hc => exact False.elim hc
        | lift hvx hncx =>
            exact whnfTy_el_not_canon_of_whnfVal fuel hvx hncx h1
      · cases h1
        exact fun h => h

private theorem whnfTy_noKan :
    ∀ (fuel : Nat) {S : Sig} {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n},
      NoKanSig S → NoKanTy A → whnfTy fuel S [] Γ A = .ok B → NoKanTy B
  | 0, _, _, _, _, _, _, _, hw => by cases hw
  | fuel + 1, S, _, Γ, A, B, hS, hA, hw => by
      cases A with
      | el a =>
          simp only [whnfTy] at hw
          obtain ⟨a', ha', h1⟩ := bind_ok hw
          obtain ⟨hna', _hva'⟩ := whnfTm_noKan_and_val fuel hS hA ha'
          split at h1
          · cases h1; trivial
          · cases h1; trivial
          · cases h1; trivial
          · cases h1; trivial
          · cases h1; trivial
          · cases h1; exact ⟨hna'.1, hna'.2⟩
          · cases h1; exact ⟨hna'.1, hna'.2⟩
          · cases h1; exact ⟨hna'.1, hna'.2⟩
          · cases h1; trivial
          · exact False.elim hna'
          · cases h1; exact hna'
          · cases h1; trivial
          · cases h1; exact hna'
          · cases h1; exact hna'
          · cases h1; trivial
          · cases h1; exact ⟨hna'.1, hna'.2⟩
          · cases h1; exact ⟨hna'.1, hna'.2.1, hna'.2.2.1, hna'.2.2.2.1, hna'.2.2.2.2⟩
          · rename_i x
            have hnx : NoKanTy (.el x) := hna'
            exact whnfTy_noKan fuel hS hnx h1
          · cases h1; exact hna'
      | glue _ _ _ _ => exact False.elim hA
      | leaf lk => cases lk <;> (cases hw; exact hA)
      | unOp op _ => cases op <;> (cases hw; exact hA)
      | binder bk _ _ => cases bk <;> (cases hw; exact hA)
      | sum _ _ | pathP _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
          cases hw; exact hA

/-! ## 4. Main Simulation Theorems (`whnfTm`/`whnfTy` → `extWhnfTm`/`extWhnfTy`) -/

/-- **Extraction Term Weak-Head Simulation (`[propext, Quot.sound]`):**
    On the dimension-free, Kan-free fragment (`d = 0`, `Φ = []`, `NoKanSig`/`NoKanTm`),
    whenever the kernel weak-head normalizer `whnfTm` reduces `t` to a canonical head `v`,
    extraction's `extWhnfTm` produces the exact same value `v` at the same fuel. -/
theorem whnfTm_sim_extWhnfTm :
    ∀ (fuel : Nat) {S : Sig} {n : Nat} {Γ : Ctx 0 n} {t v : Tm 0 n},
      NoKanSig S → NoKanTm t →
      whnfTm fuel true S [] Γ t = .ok v → IsCanonTm v →
      extWhnfTm fuel S t = some v
  | 0, _, _, _, _, _, _, _, hw, _ => by cases hw
  | fuel + 1, S, n, Γ, t, v, hS, ht, hw, hv => by
      cases t with
      | const c ls =>
          simp only [whnfTm, ↓reduceIte] at hw
          simp only [extWhnfTm]
          cases hlu : S.lookup c with
          | none =>
              simp only [hlu, CheckOutcome.ok.injEq] at hw
              subst hw; exact False.elim hv
          | some d =>
              rcases d with ⟨ty, dk, u⟩
              cases dk with
              | defDecl body =>
                  simp only [hlu] at hw ⊢
                  by_cases hlen : ls.length = u
                  · simp only [hlen, ↓reduceIte, Tm.lsubstFast_eq] at hw ⊢
                    exact whnfTm_sim_extWhnfTm fuel hS
                      (noKanTm_closedShiftFast (noKanTm_lmap _ body (hS c ty body u hlu))) hw hv
                  · simp only [hlen, ↓reduceIte, CheckOutcome.ok.injEq] at hw
                    subst hw; exact False.elim hv
              | opaqueDecl _ | axiomDecl =>
                  simp only [hlu, CheckOutcome.ok.injEq] at hw
                  subst hw; exact False.elim hv
      | ann e _ =>
          simp only [whnfTm] at hw
          simp only [extWhnfTm]
          exact whnfTm_sim_extWhnfTm fuel hS (t := e) ht hw hv
      | binOp op a b =>
          cases op with
          | app =>
              simp only [whnfTm] at hw
              obtain ⟨head', hhd', h1⟩ := bind_ok hw
              have hEqApp : mkApps (peelApps a [b]).1 (peelApps a [b]).2 = .app a b :=
                mkApps_peelApps a [b]
              have htMk : NoKanTm (mkApps (peelApps a [b]).1 (peelApps a [b]).2) := by
                rw [hEqApp]; exact ht
              obtain ⟨hnhd, hnargs⟩ := noKanTm_mkApps_inv htMk
              obtain ⟨hnhd', _⟩ := whnfTm_noKan_and_val fuel hS hnhd hhd'
              cases hsp : betaSpineStep head' #[] rfl (peelApps a [b]).2 with
              | some p =>
                  rcases p with ⟨reduced, rem⟩
                  rw [hsp] at h1
                  have hIsLam : IsCanonTm head' := by
                    cases hhd : head' with
                    | lam _ _ => trivial
                    | _ =>
                        have hnl : ∀ A body, head' ≠ .lam A body := fun A body h => by
                          rw [hhd] at h; cases h
                        rw [betaSpineStep_of_not_lam hnl] at hsp; cases hsp
                  have hsim := whnfTm_sim_extWhnfTm fuel hS hnhd hhd' hIsLam
                  simp only [extWhnfTm, hsim, Option.bind, hsp]
                  have hnRed := noKanTm_betaSpineStep (k := 0) head' #[] rfl (peelApps a [b]).2
                    hnhd' (fun _ hi => nomatch hi) hnargs hsp
                  exact whnfTm_sim_extWhnfTm fuel hS hnRed h1 hv
              | none =>
                  rw [hsp] at h1; cases h1
                  have hneArgs := peelApps_args_nonempty a [b] (List.cons_ne_nil _ _)
                  exact False.elim (not_isCanon_mkApps hneArgs hv)
          | pair | cSum | cons => cases hw; rfl
      | unOp op a =>
          cases op with
          | fst =>
              simp only [whnfTm] at hw
              obtain ⟨p', hp', h1⟩ := bind_ok hw
              obtain ⟨hnp', _⟩ := whnfTm_noKan_and_val fuel hS (t := a) ht hp'
              split at h1
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht hp' trivial
                simp only [extWhnfTm, hsim, Option.bind]
                exact whnfTm_sim_extWhnfTm fuel hS hnp'.1 h1 hv
              · cases h1; exact False.elim hv
          | snd =>
              simp only [whnfTm] at hw
              obtain ⟨p', hp', h1⟩ := bind_ok hw
              obtain ⟨hnp', _⟩ := whnfTm_noKan_and_val fuel hS (t := a) ht hp'
              split at h1
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht hp' trivial
                simp only [extWhnfTm, hsim, Option.bind]
                exact whnfTm_sim_extWhnfTm fuel hS hnp'.2 h1 hv
              · cases h1; exact False.elim hv
          | lift =>
              simp only [whnfTm] at hw
              obtain ⟨a', ha', h1⟩ := bind_ok hw
              obtain ⟨hna', _⟩ := whnfTm_noKan_and_val fuel hS (t := a) ht ha'
              split at h1
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · exact False.elim hna'
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · have hsim := whnfTm_sim_extWhnfTm fuel hS (t := a) ht ha' trivial
                cases h1; simp only [extWhnfTm, hsim, Option.bind]
              · cases h1; exact False.elim hv
          | succ | inl | inr | cList | cSusp | inTrunc | cTrunc | quotIn | inlP | inrP => cases hw; rfl
      | emptyRec C s =>
          simp only [whnfTm] at hw
          obtain ⟨s', _, h1⟩ := bind_ok hw
          cases h1; exact False.elim hv
      | boolRec C s u0 u1 =>
          simp only [whnfTm] at hw
          obtain ⟨s', hs', h1⟩ := bind_ok hw
          split at h1
          · have hsim := whnfTm_sim_extWhnfTm fuel hS ht.1 hs' trivial
            simp only [extWhnfTm, hsim, Option.bind]
            exact whnfTm_sim_extWhnfTm fuel hS ht.2.1 h1 hv
          · have hsim := whnfTm_sim_extWhnfTm fuel hS ht.1 hs' trivial
            simp only [extWhnfTm, hsim, Option.bind]
            exact whnfTm_sim_extWhnfTm fuel hS ht.2.2 h1 hv
          · cases h1; exact False.elim hv
      | natRec C z step s =>
          simp only [whnfTm] at hw
          obtain ⟨s', hs', h1⟩ := bind_ok hw
          obtain ⟨hns', _⟩ := whnfTm_noKan_and_val fuel hS ht.2.2 hs'
          cases s' with
          | leaf lk =>
              cases lk with
              | zero =>
                  have hsim := whnfTm_sim_extWhnfTm fuel hS ht.2.2 hs' trivial
                  simp only [extWhnfTm, hsim, Option.bind]
                  exact whnfTm_sim_extWhnfTm fuel hS ht.1 h1 hv
              | natLit k =>
                  have hsim := whnfTm_sim_extWhnfTm fuel hS ht.2.2 hs' trivial
                  cases k with
                  | zero =>
                      simp only [extWhnfTm, hsim, Option.bind]
                      exact whnfTm_sim_extWhnfTm fuel hS ht.1 h1 hv
                  | succ k' =>
                      simp only [extWhnfTm, hsim, Option.bind]
                      have hlit : NoKanTm (.natLit k' : Tm 0 n) := trivial
                      have hrec : NoKanTm (.natRec C z step (.natLit k')) := ⟨ht.1, ht.2.1, hlit⟩
                      exact whnfTm_sim_extWhnfTm fuel hS (noKanTm_tsubst2Fast ht.2.1 hlit hrec) h1 hv
              | _ => cases h1; exact False.elim hv
          | unOp uop k =>
              cases uop with
              | succ =>
                  have hsim := whnfTm_sim_extWhnfTm fuel hS ht.2.2 hs' trivial
                  simp only [extWhnfTm, hsim, Option.bind]
                  have hnk : NoKanTm k := hns'
                  have hrec : NoKanTm (.natRec C z step k) := ⟨ht.1, ht.2.1, hnk⟩
                  exact whnfTm_sim_extWhnfTm fuel hS (noKanTm_tsubst2Fast ht.2.1 hnk hrec) h1 hv
              | _ => cases h1; exact False.elim hv
          | _ => cases h1; exact False.elim hv
      | sumRec C u v' s =>
          simp only [whnfTm] at hw
          obtain ⟨s', hs', h1⟩ := bind_ok hw
          obtain ⟨hns', _⟩ := whnfTm_noKan_and_val fuel hS ht.2.2 hs'
          split at h1
          · have hsim := whnfTm_sim_extWhnfTm fuel hS ht.2.2 hs' trivial
            simp only [extWhnfTm, hsim, Option.bind]
            exact whnfTm_sim_extWhnfTm fuel hS (noKanTm_tsubst1Fast ht.1 hns') h1 hv
          · have hsim := whnfTm_sim_extWhnfTm fuel hS ht.2.2 hs' trivial
            simp only [extWhnfTm, hsim, Option.bind]
            exact whnfTm_sim_extWhnfTm fuel hS (noKanTm_tsubst1Fast ht.2.1 hns') h1 hv
          · cases h1; exact False.elim hv
      | listRec C z c xs =>
          simp only [whnfTm] at hw
          obtain ⟨xs', hxs', h1⟩ := bind_ok hw
          obtain ⟨hnxs', _hvxs'⟩ := whnfTm_noKan_and_val fuel hS ht.2.2 hxs'
          split at h1
          · have hsim := whnfTm_sim_extWhnfTm fuel hS ht.2.2 hxs' trivial
            simp only [extWhnfTm, hsim, Option.bind]
            exact whnfTm_sim_extWhnfTm fuel hS ht.1 h1 hv
          · rename_i hd tl
            have hsim := whnfTm_sim_extWhnfTm fuel hS ht.2.2 hxs' trivial
            simp only [extWhnfTm, hsim, Option.bind]
            have hrec : NoKanTm (.listRec C z c tl) := ⟨ht.1, ht.2.1, hnxs'.2⟩
            exact whnfTm_sim_extWhnfTm fuel hS
              (noKanTm_tsubst3Fast ht.2.1 hnxs'.1 hnxs'.2 hrec) h1 hv
          · cases h1; exact False.elim hv
      | var _ => cases hw; exact False.elim hv
      | leaf lk =>
          cases lk with
          | abort => cases hw; exact False.elim hv
          | _ => cases hw; rfl
      | cBinder bk _ _ => cases bk <;> (cases hw; rfl)
      | lam _ _ | plam _ | idIn _ _ | cPathP _ _ _ | cId _ _ _ | cQuot _ _ | cPushout _ _ _ _ _ => cases hw; rfl
      | dim1 op _ _ => cases op <;> exact False.elim ht
      | triDim1 op _ _ _ _ => cases op <;> exact False.elim ht
      | coeHit _ _ _ _ => exact False.elim ht
      | split _ _ _ _ | com _ _ _ _ _ _ | fhcom _ _ _ _ _ _
      | cGlue _ _ _ _ | glueTm _ _ _ _ _ _ | unglue _ _ _ _
      | loop _ | s1Rec _ _ _ _ | suspRec _ _ _ _ _
      | squash _ _ _ | truncRec _ _ _ _
      | idRec _ _ _ _ _
      | quotTrunc _ _ _ _ _ _ | quotRec _ _ _ _ _ | pushoutRec _ _ _ _ _ => exact False.elim ht

/-- **Extraction Type Weak-Head Simulation (`[propext, Quot.sound]`):**
    On the dimension-free, Kan-free fragment (`d = 0`, `Φ = []`, `NoKanSig`/`NoKanTy`),
    whenever the kernel weak-head normalizer `whnfTy` reduces `A` to a canonical type head `B`,
    extraction's `extWhnfTy` produces the exact same type `B` at the same fuel. -/
theorem whnfTy_sim_extWhnfTy :
    ∀ (fuel : Nat) {S : Sig} {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n},
      NoKanSig S → NoKanTy A →
      whnfTy fuel S [] Γ A = .ok B → IsCanonTy B →
      extWhnfTy fuel S A = some B
  | 0, _, _, _, _, _, _, _, hw, _ => by cases hw
  | fuel + 1, S, _, Γ, A, B, hS, hA, hw, hB => by
      cases A with
      | el a =>
          simp only [whnfTy] at hw
          obtain ⟨a', ha', h1⟩ := bind_ok hw
          obtain ⟨hna', hva'⟩ := whnfTm_noKan_and_val fuel hS hA ha'
          split at h1
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · exact False.elim hna'
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · have hsim := whnfTm_sim_extWhnfTm fuel hS hA ha' trivial
            cases h1; simp only [extWhnfTy, hsim, Option.bind]
          · cases hva' with
            | canon hc => exact False.elim hc
            | lift hvx hncx =>
                exact False.elim (whnfTy_el_not_canon_of_whnfVal fuel hvx hncx h1 hB)
          · cases h1; exact False.elim hB
      | glue _ _ _ _ => exact False.elim hA
      | leaf lk => cases lk <;> (cases hw; rfl)
      | unOp op _ => cases op <;> (cases hw; rfl)
      | binder bk _ _ => cases bk <;> (cases hw; rfl)
      | sum _ _ | pathP _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
          cases hw; rfl

/-! ## 5. Stretch Corollary: Kernel F2-Skeleton Normalization Passes `extNormTy` -/

/-- Recursive kernel normalization of a type `A : Ty 0 n` into an `F2` skeleton `B : Ty 0 n`
    by interleaving `whnfTy` with structural descent through `Sum`, `Π`, `Σ`, and `List`
    (covering computed type families such as `El (Tup 2) ↦ Nat × (Nat × Bool)`). -/
inductive KernF2Norm (S : Sig) : {n : Nat} → Ctx 0 n → Ty 0 n → Ty 0 n → Nat → Prop where
  | f2 {n : Nat} {Γ : Ctx 0 n} {A : Ty 0 n} :
      A.isF2Skeleton = true → KernF2Norm S Γ A A 0
  | atom {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n} {f : Nat} :
      whnfTy f S [] Γ A = .ok B →
      (B = .empty ∨ B = .unit ∨ B = .bool ∨ B = .nat ∨
        (∃ P a0 a1, B = .pathP P a0 a1) ∨ (∃ T a0 a1, B = .id T a0 a1)) →
      KernF2Norm S Γ A B f
  | sum {n : Nat} {Γ : Ctx 0 n} {A A1 A2 B1 B2 : Ty 0 n} {f0 f1 f2 : Nat} :
      whnfTy f0 S [] Γ A = .ok (.sum A1 A2) →
      KernF2Norm S Γ A1 B1 f1 →
      KernF2Norm S Γ A2 B2 f2 →
      KernF2Norm S Γ A (.sum B1 B2) (max f0 (max f1 f2 + 1))
  | pi {n : Nat} {Γ : Ctx 0 n} {A A1 B1 : Ty 0 n} {A2 B2 : Ty 0 (n + 1)} {f0 f1 f2 : Nat} :
      whnfTy f0 S [] Γ A = .ok (.pi A1 A2) →
      KernF2Norm S Γ A1 B1 f1 →
      KernF2Norm S (Γ.snoc A1) A2 B2 f2 →
      KernF2Norm S Γ A (.pi B1 B2) (max f0 (max f1 f2 + 1))
  | sigma {n : Nat} {Γ : Ctx 0 n} {A A1 B1 : Ty 0 n} {A2 B2 : Ty 0 (n + 1)} {f0 f1 f2 : Nat} :
      whnfTy f0 S [] Γ A = .ok (.sigma A1 A2) →
      KernF2Norm S Γ A1 B1 f1 →
      KernF2Norm S (Γ.snoc A1) A2 B2 f2 →
      KernF2Norm S Γ A (.sigma B1 B2) (max f0 (max f1 f2 + 1))
  | list {n : Nat} {Γ : Ctx 0 n} {A A1 B1 : Ty 0 n} {f0 f1 : Nat} :
      whnfTy f0 S [] Γ A = .ok (.list A1) →
      KernF2Norm S Γ A1 B1 f1 →
      KernF2Norm S Γ A (.list B1) (max f0 (f1 + 1))

/-- Any `F2`-skeleton type `A` is fixed by `whnfTy` at every nonzero fuel. -/
private theorem whnfTy_of_isF2Skeleton :
    ∀ {f : Nat} {S : Sig} {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n},
      A.isF2Skeleton = true → whnfTy f S [] Γ A = .ok B → B = A
  | 0, _, _, _, _, _, _, hw => by cases hw
  | _ + 1, _, _, _, A, _, hf2, hw => by
      cases A with
      | el _ | glue _ _ _ _ => cases hf2
      | leaf lk => cases lk <;> (cases hw; rfl)
      | unOp op _ => cases op <;> (cases hw; rfl)
      | binder bk _ _ => cases bk <;> (cases hw; rfl)
      | sum _ _ | pathP _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
          cases hw; rfl

private theorem kernF2Norm_isF2 :
    ∀ {S : Sig} {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n} {fuel : Nat},
      KernF2Norm S Γ A B fuel → B.isF2Skeleton = true
  | _, _, _, _, _, _, .f2 hf2 => hf2
  | _, _, _, _, _, _, .atom _ h => by
      rcases h with rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  | _, _, _, _, _, _, .sum _ h1 h2 => by
      simp [Ty.isF2Skeleton, kernF2Norm_isF2 h1, kernF2Norm_isF2 h2]
  | _, _, _, _, _, _, .pi _ h1 h2 => by
      simp [Ty.isF2Skeleton, kernF2Norm_isF2 h1, kernF2Norm_isF2 h2]
  | _, _, _, _, _, _, .sigma _ h1 h2 => by
      simp [Ty.isF2Skeleton, kernF2Norm_isF2 h1, kernF2Norm_isF2 h2]
  | _, _, _, _, _, _, .list _ h1 => by
      simp [Ty.isF2Skeleton, kernF2Norm_isF2 h1]

private theorem kernF2Norm_eq_of_isF2 :
    ∀ {S : Sig} {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n} {fuel : Nat},
      A.isF2Skeleton = true → KernF2Norm S Γ A B fuel → B = A
  | _, _, _, _, _, _, _, .f2 _ => rfl
  | _, _, _, _, _, _, hf2, .atom hw _ => whnfTy_of_isF2Skeleton hf2 hw
  | _, _, _, _, _, _, hf2, .sum hw h1 h2 => by
      have heq := whnfTy_of_isF2Skeleton hf2 hw
      subst heq
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
      rw [kernF2Norm_eq_of_isF2 hf2.1 h1, kernF2Norm_eq_of_isF2 hf2.2 h2]
  | _, _, _, _, _, _, hf2, .pi hw h1 h2 => by
      have heq := whnfTy_of_isF2Skeleton hf2 hw
      subst heq
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
      rw [kernF2Norm_eq_of_isF2 hf2.1 h1, kernF2Norm_eq_of_isF2 hf2.2 h2]
  | _, _, _, _, _, _, hf2, .sigma hw h1 h2 => by
      have heq := whnfTy_of_isF2Skeleton hf2 hw
      subst heq
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
      rw [kernF2Norm_eq_of_isF2 hf2.1 h1, kernF2Norm_eq_of_isF2 hf2.2 h2]
  | _, _, _, _, _, _, hf2, .list hw h1 => by
      have heq := whnfTy_of_isF2Skeleton hf2 hw
      subst heq
      simp only [Ty.isF2Skeleton] at hf2
      rw [kernF2Norm_eq_of_isF2 hf2 h1]

private theorem kernF2Norm_extNormTy_ge :
    ∀ {S : Sig} {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n} {fuel : Nat},
      NoKanSig S → NoKanTy A → KernF2Norm S Γ A B fuel →
      ∀ {fuel' : Nat}, fuel ≤ fuel' → extNormTy (fuel' + 1) S A = some B
  | _, _, _, _, _, _, _, _, .f2 hf2, _, _ => extNormTy_id_of_f2 _ _ hf2
  | S, _, Γ, A, B, _, hS, hA, .atom hw hAtom, fuel', hle => by
      cases hf2 : A.isF2Skeleton with
      | true =>
          rw [extNormTy_id_of_f2 _ _ hf2, whnfTy_of_isF2Skeleton hf2 hw]
      | false =>
          have hw' := whnfTy_mono_ok (Nat.le_trans hle (Nat.le_succ fuel')) hw
          have hcan : IsCanonTy B := by
            rcases hAtom with rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
          have hsim := whnfTy_sim_extWhnfTy (fuel' + 1) hS hA hw' hcan
          exact extNormTy_succ_atom fuel' S hf2 hsim hAtom
  | S, _, Γ, A, _, _, hS, hA, @KernF2Norm.sum _ _ _ _ _ A1 A2 B1 B2 f0 f1 f2 hw h1 h2, fuel', hle => by
      cases hf2 : A.isF2Skeleton with
      | true =>
          rw [extNormTy_id_of_f2 _ _ hf2, kernF2Norm_eq_of_isF2 hf2 (.sum hw h1 h2)]
      | false =>
          have hf0 : f0 ≤ fuel' + 1 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans hle (Nat.le_succ _))
          have hsub : max f1 f2 + 1 ≤ fuel' := Nat.le_trans (Nat.le_max_right _ _) hle
          cases fuel' with
          | zero => omega
          | succ k =>
              have hf1 : f1 ≤ k := by omega
              have hf2' : f2 ≤ k := by omega
              have hw' := whnfTy_mono_ok hf0 hw
              have hnk := whnfTy_noKan (k + 2) hS hA hw'
              have hsim := whnfTy_sim_extWhnfTy (k + 2) hS hA hw' trivial
              have ih1 := kernF2Norm_extNormTy_ge hS hnk.1 h1 hf1
              have ih2 := kernF2Norm_extNormTy_ge hS hnk.2 h2 hf2'
              rw [extNormTy_succ_of_false k S hf2, hsim]
              simp only [Option.bind, ih1, ih2]
  | S, _, Γ, A, _, _, hS, hA, @KernF2Norm.pi _ _ _ _ _ A1 B1 A2 B2 f0 f1 f2 hw h1 h2, fuel', hle => by
      cases hf2 : A.isF2Skeleton with
      | true =>
          rw [extNormTy_id_of_f2 _ _ hf2, kernF2Norm_eq_of_isF2 hf2 (.pi hw h1 h2)]
      | false =>
          have hf0 : f0 ≤ fuel' + 1 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans hle (Nat.le_succ _))
          have hsub : max f1 f2 + 1 ≤ fuel' := Nat.le_trans (Nat.le_max_right _ _) hle
          cases fuel' with
          | zero => omega
          | succ k =>
              have hf1 : f1 ≤ k := by omega
              have hf2' : f2 ≤ k := by omega
              have hw' := whnfTy_mono_ok hf0 hw
              have hnk := whnfTy_noKan (k + 2) hS hA hw'
              have hsim := whnfTy_sim_extWhnfTy (k + 2) hS hA hw' trivial
              have ih1 := kernF2Norm_extNormTy_ge hS hnk.1 h1 hf1
              have ih2 := kernF2Norm_extNormTy_ge hS hnk.2 h2 hf2'
              rw [extNormTy_succ_of_false k S hf2, hsim]
              simp only [Option.bind, ih1, ih2]
  | S, _, Γ, A, _, _, hS, hA, @KernF2Norm.sigma _ _ _ _ _ A1 B1 A2 B2 f0 f1 f2 hw h1 h2, fuel', hle => by
      cases hf2 : A.isF2Skeleton with
      | true =>
          rw [extNormTy_id_of_f2 _ _ hf2, kernF2Norm_eq_of_isF2 hf2 (.sigma hw h1 h2)]
      | false =>
          have hf0 : f0 ≤ fuel' + 1 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans hle (Nat.le_succ _))
          have hsub : max f1 f2 + 1 ≤ fuel' := Nat.le_trans (Nat.le_max_right _ _) hle
          cases fuel' with
          | zero => omega
          | succ k =>
              have hf1 : f1 ≤ k := by omega
              have hf2' : f2 ≤ k := by omega
              have hw' := whnfTy_mono_ok hf0 hw
              have hnk := whnfTy_noKan (k + 2) hS hA hw'
              have hsim := whnfTy_sim_extWhnfTy (k + 2) hS hA hw' trivial
              have ih1 := kernF2Norm_extNormTy_ge hS hnk.1 h1 hf1
              have ih2 := kernF2Norm_extNormTy_ge hS hnk.2 h2 hf2'
              rw [extNormTy_succ_of_false k S hf2, hsim]
              simp only [Option.bind, ih1, ih2]
  | S, _, Γ, A, _, _, hS, hA, @KernF2Norm.list _ _ _ _ _ A1 B1 f0 f1 hw h1, fuel', hle => by
      cases hf2 : A.isF2Skeleton with
      | true =>
          rw [extNormTy_id_of_f2 _ _ hf2, kernF2Norm_eq_of_isF2 hf2 (.list hw h1)]
      | false =>
          have hf0 : f0 ≤ fuel' + 1 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans hle (Nat.le_succ _))
          have hsub : f1 + 1 ≤ fuel' := Nat.le_trans (Nat.le_max_right _ _) hle
          cases fuel' with
          | zero => omega
          | succ k =>
              have hf1 : f1 ≤ k := by omega
              have hw' := whnfTy_mono_ok hf0 hw
              have hnk : NoKanTy (.list A1) := whnfTy_noKan (k + 2) hS hA hw'
              have hnk1 : NoKanTy A1 := hnk
              have hsim := whnfTy_sim_extWhnfTy (k + 2) hS hA hw' trivial
              have ih1 := kernF2Norm_extNormTy_ge hS hnk1 h1 hf1
              rw [extNormTy_succ_of_false k S hf2, hsim]
              simp only [Option.bind, ih1]

/-- **Recursive `F2`-Skeleton Normalization Simulation (`[propext, Quot.sound]`):**
    Any Kan-free type `A : Ty 0 n` that the kernel recursively reduces to an `F2` skeleton `B`
    (such as a computed type family `El (Tup 2) ↦ Nat × (Nat × Bool)`) passes extraction's
    `extNormTy (fuel + 1) S A = some B` with `B.isF2Skeleton = true`. -/
theorem kernF2Norm_extNormTy
    {S : Sig} {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n} {fuel : Nat}
    (hS : NoKanSig S) (hA : NoKanTy A) (hn : KernF2Norm S Γ A B fuel) :
    extNormTy (fuel + 1) S A = some B ∧ B.isF2Skeleton = true :=
  ⟨kernF2Norm_extNormTy_ge hS hA hn (Nat.le_refl _), kernF2Norm_isF2 hn⟩

/-- **Direct `whnfTy` → `extNormTy` Corollary (`[propext, Quot.sound]`):**
    If the kernel's `whnfTy` reduces a Kan-free type `A` directly to an `F2` skeleton `B`,
    then extraction's `extNormTy` accepts `A` and returns `some B` at `fuel + 1` (or `fuel + 2`
    when `B` is compound, since `extNormTy` descends one level into `sum`/`pi`/`sigma`/`list`). -/
theorem whnfTy_f2_extNormTy
    (fuel : Nat) {S : Sig} {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n}
    (hS : NoKanSig S) (hA : NoKanTy A)
    (hw : whnfTy fuel S [] Γ A = .ok B) (hf2 : B.isF2Skeleton = true) :
    extNormTy (fuel + 2) S A = some B := by
  have hnorm : KernF2Norm S Γ A B (max fuel 1) := by
    cases B with
    | leaf lk =>
        cases lk with
        | empty =>
            exact .atom (whnfTy_mono_ok (Nat.le_max_left fuel 1) hw) (Or.inl rfl)
        | unit =>
            exact .atom (whnfTy_mono_ok (Nat.le_max_left fuel 1) hw) (Or.inr (Or.inl rfl))
        | bool =>
            exact .atom (whnfTy_mono_ok (Nat.le_max_left fuel 1) hw) (Or.inr (Or.inr (Or.inl rfl)))
        | nat =>
            exact .atom (whnfTy_mono_ok (Nat.le_max_left fuel 1) hw)
              (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | u _ | s1 => cases hf2
    | pathP P a0 a1 =>
        exact .atom (whnfTy_mono_ok (Nat.le_max_left fuel 1) hw)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨P, a0, a1, rfl⟩)))))
    | id T a0 a1 =>
        exact .atom (whnfTy_mono_ok (Nat.le_max_left fuel 1) hw)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨T, a0, a1, rfl⟩)))))
    | sum B1 B2 =>
        simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
        exact .sum hw (.f2 hf2.1) (.f2 hf2.2)
    | binder bk B1 B2 =>
        cases bk with
        | pi =>
            simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
            exact .pi hw (.f2 hf2.1) (.f2 hf2.2)
        | sigma =>
            simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
            exact .sigma hw (.f2 hf2.1) (.f2 hf2.2)
    | unOp op B1 =>
        cases op with
        | list =>
            simp only [Ty.isF2Skeleton] at hf2
            exact .list hw (.f2 hf2)
        | susp | trunc => cases hf2
    | el _ | glue _ _ _ _ | quot _ _ | pushout _ _ _ _ _ => cases hf2
  exact kernF2Norm_extNormTy_ge hS hA hnorm (by omega)

end Feijoa.Bridge

