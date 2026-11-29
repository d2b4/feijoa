import Feijoa.Rules.Inversion
import Feijoa.Syntax.FastSubst

/-!
# Stage 1 Open `F3` Reduction & Cofibration Utilities (`Feijoa.Extract.Reduce`)

Self-contained (`Extract`-layer, zero `Kernel` imports) open `defDecl`-only reduction
and cofibration utilities backing `F3` static `Glue`/`ua` residualization and
`--lift-bool` hoisting in `Feijoa.Extract.Residualize`, strictly within
`[propext, Quot.sound]`:

1. **Constructive cofibration satisfaction & refutation (`extCofSatBool`, `extCofEval0`,
   `stripFresh0Aux`, `isRefutable0`):**
   - `extCofSatBool_id_sound` certifies closed/open constant true cofibrations at any `d`.
   - `stripFresh0Aux` uses `CofEntails.all_fresh` to refute universal boundary cofibrations
     such as `∀ i. (i = 0 ∨ i = 1)` produced inside Angiuli et al. §2.11 `comGlueReduct`.
2. **Dimension unshifting (`tryUnshiftTm0`):**
   Recovers a dimension-independent term `t0 : Tm 0 n` from `t : Tm 1 n` with `t0.dshift = t`
   (used by `--lift-bool` to hoist `Bool` scrutinees out of universe paths).
3. **Open `defDecl`-only reduction (`TyRed`, `TmRed`):**
   - Preserves `TyEq` / `TmEq` and `TyWf` / `HasType` at arbitrary `(d, n)` under `Φ = []`.
   - Closed under parallel term substitution (`TyRed.tsubst`, `TmRed.tsubst`).
   - Strictly `defDecl`-only (never unfolds `opaqueDecl` or `axiomDecl`).
4. **Fuel-bounded open weak-head and type normalizers (`extWhnfTy`, `extWhnfTm`,
   `extNormTy`)** with soundness proofs into `TyRed` / `TmRed`.
-/

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Constructive Cofibration Satisfaction & Refutation -/

/-- Constructive boolean evaluator for `Cof` satisfaction under `DSub.id`. -/
def extCofSatBool {k d : Nat} (ρ : DSub k d) : Cof d → Bool
  | .ceq r s => decide (r.subst ρ = s.subst ρ)
  | .cor a b => extCofSatBool ρ a || extCofSatBool ρ b
  | .cand a b => extCofSatBool ρ a && extCofSatBool ρ b
  | .call a => extCofSatBool (DSub.lift ρ) a

/-- Constructive boolean truth value of a 0-dimensional cofibration `φ : Cof 0`. -/
def extCofEval0 (φ : Cof 0) : Bool :=
  extCofSatBool DSub.id φ

theorem extCofSatBool_id_sound :
    ∀ {d : Nat} {a : Cof d}, extCofSatBool (DSub.id (d := d)) a = true → CofEntails (d := d) [] a
  | _, .ceq r s, h => by
      simp only [extCofSatBool, Dim.subst_id, decide_eq_true_eq] at h
      subst h
      exact .refl r
  | _, .cor a b, h => by
      simp only [extCofSatBool, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact .or_l (extCofSatBool_id_sound ha)
      · exact .or_r (extCofSatBool_id_sound hb)
  | _, .cand a b, h => by
      simp only [extCofSatBool, Bool.and_eq_true] at h
      exact .and_intro (extCofSatBool_id_sound h.1) (extCofSatBool_id_sound h.2)
  | d, .call a, h => by
      simp only [extCofSatBool, DSub.lift_id] at h
      exact .all_intro (extCofSatBool_id_sound (d := d + 1) h)

theorem extCofEval0_sound {φ : Cof 0} (h : extCofEval0 φ = true) :
    CofEntails (d := 0) [] φ :=
  extCofSatBool_id_sound h

/-- Fuel-bounded structural stripping of endpoint comparisons (`var 0 = 0`, `var 0 = 1`)
    from disjunctions under `∀ i.` via `CofEntails.all_fresh`, turning e.g.
    `∀ i. (i = 0 ∨ i = 1)` into `∀ i. (⊥ ∨ ⊥)` (reduces directly in Lean's kernel by `rfl`). -/
def stripFresh0Aux : Nat → Cof 1 → Cof 1
  | 0, c => c
  | _ + 1, .ceq (.var _) .zero => .cbot
  | _ + 1, .ceq .zero (.var _) => .cbot
  | _ + 1, .ceq (.var _) .one => .cbot
  | _ + 1, .ceq .one (.var _) => .cbot
  | _ + 1, .ceq .zero .zero => .ceq .zero .zero
  | _ + 1, .ceq .zero .one => .ceq .zero .one
  | _ + 1, .ceq .one .zero => .ceq .one .zero
  | _ + 1, .ceq .one .one => .ceq .one .one
  | _ + 1, .ceq (.var i) (.var j) => .ceq (.var i) (.var j)
  | fuel + 1, .cor a b => .cor (stripFresh0Aux fuel a) (stripFresh0Aux fuel b)
  | _ + 1, .cand a b => .cand a b
  | _ + 1, .call a => .call a

private theorem cof_all_mono {Φ : FaceCtx 0} {a b : Cof 1}
    (himp : CofEntails (a :: Φ.dshift) b) (h : CofEntails Φ (.call a)) :
    CofEntails Φ (.call b) := by
  refine .all_intro ?_
  have ha : CofEntails Φ.dshift a := by
    have h0 := CofEntails.all_elim (Dim.var 0) h.dshift
    have hsub : (a.dsubst (DSub.lift (DSub.shift (d := 0)))).dsubst1 (.var 0) = a := by
      rw [Cof.dsubst1, Cof.dsubst_comp]
      have hid : DSub.comp (DSub.single (.var 0)) (DSub.lift (DSub.shift (d := 0))) = DSub.id (d := 1) := by
        funext i
        refine Fin.cases rfl (fun j => Fin.elim0 j) i
      rw [hid, Cof.dsubst_id]
    rw [hsub] at h0
    exact h0
  exact CofEntails.cut1 ha himp

private theorem fin1_eq_zero (i : Fin 1) : i = 0 :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))

private theorem stripFresh0Aux_or_sound {Φ : FaceCtx 0} :
    ∀ (fuel : Nat) (a k : Cof 1),
      CofEntails Φ (.call (.cor a k)) →
      CofEntails Φ (.call (.cor (stripFresh0Aux fuel a) k))
  | 0, _, _, h => h
  | _ + 1, .ceq (.var i) .zero, k, h => by
      have hi : i = 0 := fin1_eq_zero i
      subst hi
      have hk : CofEntails Φ (.call k) := CofEntails.all_fresh .zero h
      exact cof_all_mono (.or_r (.head _ _)) hk
  | _ + 1, .ceq .zero (.var i), k, h => by
      have hi : i = 0 := fin1_eq_zero i
      subst hi
      have h' : CofEntails Φ (.call (.cor (.ceq (.var 0) .zero) k)) :=
        cof_all_mono (.or_elim (.or_l (.symm (.head _ _))) (.or_r (.head _ _)) (.head _ _)) h
      have hk : CofEntails Φ (.call k) := CofEntails.all_fresh .zero h'
      exact cof_all_mono (.or_r (.head _ _)) hk
  | _ + 1, .ceq (.var i) .one, k, h => by
      have hi : i = 0 := fin1_eq_zero i
      subst hi
      have hk : CofEntails Φ (.call k) := CofEntails.all_fresh .one h
      exact cof_all_mono (.or_r (.head _ _)) hk
  | _ + 1, .ceq .one (.var i), k, h => by
      have hi : i = 0 := fin1_eq_zero i
      subst hi
      have h' : CofEntails Φ (.call (.cor (.ceq (.var 0) .one) k)) :=
        cof_all_mono (.or_elim (.or_l (.symm (.head _ _))) (.or_r (.head _ _)) (.head _ _)) h
      have hk : CofEntails Φ (.call k) := CofEntails.all_fresh .one h'
      exact cof_all_mono (.or_r (.head _ _)) hk
  | _ + 1, .ceq .zero .zero, _, h => by simp only [stripFresh0Aux]; exact h
  | _ + 1, .ceq .zero .one, _, h => by simp only [stripFresh0Aux]; exact h
  | _ + 1, .ceq .one .zero, _, h => by simp only [stripFresh0Aux]; exact h
  | _ + 1, .ceq .one .one, _, h => by simp only [stripFresh0Aux]; exact h
  | _ + 1, .ceq (.var _) (.var _), _, h => by simp only [stripFresh0Aux]; exact h
  | _ + 1, .cand _ _, _, h => by simp only [stripFresh0Aux]; exact h
  | _ + 1, .call _, _, h => by simp only [stripFresh0Aux]; exact h
  | fuel + 1, .cor a b, k, h => by
      simp only [stripFresh0Aux]
      have h1 : CofEntails Φ (.call (.cor a (.cor b k))) :=
        cof_all_mono (.or_elim
          (.or_elim (.or_l (.head _ _)) (.or_r (.or_l (.head _ _))) (.head _ _))
          (.or_r (.or_r (.head _ _)))
          (.head _ _)) h
      have h2 := stripFresh0Aux_or_sound fuel a (.cor b k) h1
      have h3 : CofEntails Φ (.call (.cor b (.cor (stripFresh0Aux fuel a) k))) :=
        cof_all_mono (.or_elim
          (.or_r (.or_l (.head _ _)))
          (.or_elim (.or_l (.head _ _)) (.or_r (.or_r (.head _ _))) (.head _ _))
          (.head _ _)) h2
      have h4 := stripFresh0Aux_or_sound fuel b (.cor (stripFresh0Aux fuel a) k) h3
      exact cof_all_mono (.or_elim
        (.or_l (.or_r (.head _ _)))
        (.or_elim (.or_l (.or_l (.head _ _))) (.or_r (.head _ _)) (.head _ _))
        (.head _ _)) h4

private theorem stripFresh0Aux_sound {Φ : FaceCtx 0} (fuel : Nat) (a : Cof 1)
    (h : CofEntails Φ (.call a)) : CofEntails Φ (.call (stripFresh0Aux fuel a)) := by
  have h1 : CofEntails Φ (.call (.cor a .cbot)) := cof_all_mono (.or_l (.head _ _)) h
  have h2 := stripFresh0Aux_or_sound fuel a .cbot h1
  exact cof_all_mono
    (.or_elim (.head _ _) (.absurd (.head _ _)) (.head _ _)) h2

private def cofMeasure {d : Nat} : Cof d → Nat
  | .ceq _ _ => 1
  | .cor a b => cofMeasure a + cofMeasure b + 1
  | .cand a b => cofMeasure a + cofMeasure b + 1
  | .call a => cofMeasure a + 1

/-- Structurally recursive fuel-bounded refutation check for 0-dimensional cofibrations
    (recognizes `0 = 1`, `1 = 0`, boolean combinations, and fresh-variable universal
    boundaries such as `∀ i. (i = 0 ∨ i = 1)` from `comGlueReduct`). -/
def isRefutable0Aux : Nat → Cof 0 → Bool
  | 0, _ => false
  | fuel + 1, φ =>
      match φ with
      | .ceq .zero .one => true
      | .ceq .one .zero => true
      | .ceq _ _ => false
      | .cor a b => isRefutable0Aux fuel a && isRefutable0Aux fuel b
      | .cand a b => isRefutable0Aux fuel a || isRefutable0Aux fuel b
      | .call a =>
          let a' := stripFresh0Aux (cofMeasure a) a
          isRefutable0Aux fuel (a'.dsubst1 .zero) || isRefutable0Aux fuel (a'.dsubst1 .one)

/-- Constructive refutation check for 0-dimensional cofibrations. -/
def isRefutable0 (φ : Cof 0) : Bool :=
  isRefutable0Aux (cofMeasure φ) φ

private theorem isRefutable0Aux_sound :
    ∀ {fuel : Nat} {φ : Cof 0}, isRefutable0Aux fuel φ = true → CofEntails (d := 0) [φ] .cbot
  | 0, _, h => by cases h
  | fuel + 1, .ceq .zero .one, _ => CofEntails.head [] .cbot
  | fuel + 1, .ceq .one .zero, _ => (CofEntails.head [] (.ceq .one .zero)).symm
  | fuel + 1, .ceq .zero .zero, h | fuel + 1, .ceq .one .one, h => by cases h
  | fuel + 1, .ceq (.var i) _, _ | fuel + 1, .ceq _ (.var i), _ => Fin.elim0 i
  | fuel + 1, .cor a b, h => by
      simp only [isRefutable0Aux, Bool.and_eq_true] at h
      have ha : CofEntails [a, .cor a b] .cbot :=
        (isRefutable0Aux_sound h.1).weaken (fun _ hm => by cases hm with | head => exact List.mem_cons_self | tail _ hn => cases hn)
      have hb : CofEntails [b, .cor a b] .cbot :=
        (isRefutable0Aux_sound h.2).weaken (fun _ hm => by cases hm with | head => exact List.mem_cons_self | tail _ hn => cases hn)
      exact .or_elim ha hb (CofEntails.head [] (.cor a b))
  | fuel + 1, .cand a b, h => by
      simp only [isRefutable0Aux, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact .and_elim (CofEntails.head [] (.cand a b))
          ((isRefutable0Aux_sound ha).weaken (fun _ hm => by
            cases hm with | head => exact List.mem_cons_of_mem _ List.mem_cons_self | tail _ hn => cases hn))
      · exact .and_elim (CofEntails.head [] (.cand a b))
          ((isRefutable0Aux_sound hb).weaken (fun _ hm => by
            cases hm with | head => exact List.mem_cons_self | tail _ hn => cases hn))
  | fuel + 1, .call a, h => by
      simp only [isRefutable0Aux, Bool.or_eq_true] at h
      have hstrip : CofEntails [.call a] (.call (stripFresh0Aux (cofMeasure a) a)) :=
        stripFresh0Aux_sound (cofMeasure a) a (CofEntails.head [] (.call a))
      rcases h with h0 | h1
      · have he : CofEntails [.call a] ((stripFresh0Aux (cofMeasure a) a).dsubst1 .zero) := .all_elim .zero hstrip
        have hbot : CofEntails [(stripFresh0Aux (cofMeasure a) a).dsubst1 .zero, .call a] .cbot :=
          (isRefutable0Aux_sound h0).weaken (fun _ hm => by cases hm with | head => exact List.mem_cons_self | tail _ hn => cases hn)
        exact CofEntails.cut1 he hbot
      · have he : CofEntails [.call a] ((stripFresh0Aux (cofMeasure a) a).dsubst1 .one) := .all_elim .one hstrip
        have hbot : CofEntails [(stripFresh0Aux (cofMeasure a) a).dsubst1 .one, .call a] .cbot :=
          (isRefutable0Aux_sound h1).weaken (fun _ hm => by cases hm with | head => exact List.mem_cons_self | tail _ hn => cases hn)
        exact CofEntails.cut1 he hbot

theorem isRefutable0_sound {φ : Cof 0} (h : isRefutable0 φ = true) :
    CofEntails (d := 0) [φ] .cbot :=
  isRefutable0Aux_sound h

/-! ## 2. Dimension & Binder Unshifting (`tryUnshiftTm0`, `tryUnshiftTyVar0`, for `--lift-bool`) -/

/-- Certified dimension unshift: recovers `t0 : Tm 0 n` from `t : Tm 1 n` when `t` does not
    mention dimension variable `0` (`t0.dshift = t` checked by decidable equality; zero
    `WellFounded.fix` so it reduces directly in Lean's kernel by `rfl`). -/
def tryUnshiftTm0 {n : Nat} (t : Tm 1 n) : Option (Tm 0 n) :=
  let t0 := t.dsubst1Fast .zero
  if t0.dshiftFast = t then some t0 else none

theorem tryUnshiftTm0_sound {n : Nat} {t : Tm 1 n} {t0 : Tm 0 n}
    (h : tryUnshiftTm0 t = some t0) : t0.dshift = t := by
  unfold tryUnshiftTm0 at h
  simp only [Tm.dsubst1Fast_eq, Tm.dshiftFast_eq] at h
  by_cases heq : (t.dsubst1 .zero).dshift = t
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    subst h; exact heq
  · simp [heq] at h

/-- Certified check that a type `C : Ty d (n + 1)` is independent of term variable `0`,
    returning `some C0` with `C0.tshift = C`. -/
def tryUnshiftTyVar0 {d n : Nat} (C : Ty d (n + 1)) : Option (Ty d n) :=
  let C0 := C.tsubst1Fast .true
  if C0.tshiftFast = C then some C0 else none

theorem tryUnshiftTyVar0_sound {d n : Nat} {C : Ty d (n + 1)} {C0 : Ty d n}
    (h : tryUnshiftTyVar0 C = some C0) : C0.tshift = C := by
  unfold tryUnshiftTyVar0 at h
  simp only [Ty.tsubst1Fast_eq, Ty.tshiftFast_eq] at h
  by_cases heq : (C.tsubst1 .true).tshift = C
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    subst h; exact heq
  · simp [heq] at h

/-! ## 3. Open `defDecl`-Only Reduction (`TyRed`, `TmRed`) -/

mutual
  /-- Open `defDecl`-only type reduction at arbitrary `(d, n)` under `Φ = []`. -/
  inductive TyRed (S : Sig) : {d n : Nat} → Ty d n → Ty d n → Prop where
    | refl {d n : Nat} {A : Ty d n} : TyRed S A A
    | trans {d n : Nat} {A B C : Ty d n} : TyRed S A B → TyRed S B C → TyRed S A C
    | sum {d n : Nat} {A A' B B' : Ty d n} :
        TyRed S A A' → TyRed S B B' → TyRed S (.sum A B) (.sum A' B')
    | pi {d n : Nat} {A A' : Ty d n} {B B' : Ty d (n + 1)} :
        TyRed S A A' → TyRed S B B' → TyRed S (.pi A B) (.pi A' B')
    | sigma {d n : Nat} {A A' : Ty d n} {B B' : Ty d (n + 1)} :
        TyRed S A A' → TyRed S B B' → TyRed S (.sigma A B) (.sigma A' B')
    | list {d n : Nat} {A A' : Ty d n} :
        TyRed S A A' → TyRed S (.list A) (.list A')
    | susp {d n : Nat} {A A' : Ty d n} :
        TyRed S A A' → TyRed S (.susp A) (.susp A')
    | trunc {d n : Nat} {A A' : Ty d n} :
        TyRed S A A' → TyRed S (.trunc A) (.trunc A')
    | quot {d n : Nat} {A A' : Ty d n} {R R' : Ty d (n + 2)} :
        TyRed S A A' → TyRed S R R' → TyRed S (.quot A R) (.quot A' R')
    | pushout {d n : Nat} {A A' B B' C C' : Ty d n} {f f' g g' : Tm d n} :
        TyRed S A A' → TyRed S B B' → TyRed S C C' →
        TmRed S f f' → TmRed S g g' →
        TyRed S (.pushout A B C f g) (.pushout A' B' C' f' g')
    | el_cong {d n : Nat} {a a' : Tm d n} :
        TmRed S a a' → TyRed S (.el a) (.el a')
    | el_cEmpty {d n : Nat} {l : Lvl} : TyRed S (d := d) (n := n) (.el (.cEmpty l)) .empty
    | el_cUnit {d n : Nat} {l : Lvl} : TyRed S (d := d) (n := n) (.el (.cUnit l)) .unit
    | el_cBool {d n : Nat} {l : Lvl} : TyRed S (d := d) (n := n) (.el (.cBool l)) .bool
    | el_cNat {d n : Nat} {l : Lvl} : TyRed S (d := d) (n := n) (.el (.cNat l)) .nat
    | el_cU {d n : Nat} {l j : Lvl} : TyRed S (d := d) (n := n) (.el (.cU l j)) (.u j)
    | el_cSum {d n : Nat} {a b : Tm d n} :
        TyRed S (.el (.cSum a b)) (.sum (.el a) (.el b))
    | el_cPi {d n : Nat} {a : Tm d n} {b : Tm d (n + 1)} :
        TyRed S (.el (.cPi a b)) (.pi (.el a) (.el b))
    | el_cSigma {d n : Nat} {a : Tm d n} {b : Tm d (n + 1)} :
        TyRed S (.el (.cSigma a b)) (.sigma (.el a) (.el b))
    | el_cPathP {d n : Nat} {a : Tm (d + 1) n} {a0 a1 : Tm d n} :
        TyRed S (.el (.cPathP a a0 a1)) (.pathP (.el a) a0 a1)
    | el_cGlue {d n : Nat} {φ : Cof d} {t e b : Tm d n} :
        TyRed S (.el (.cGlue φ t e b)) (.glue φ (.el t) e (.el b))
    | el_cList {d n : Nat} {a : Tm d n} :
        TyRed S (.el (.cList a)) (.list (.el a))
    | el_cS1 {d n : Nat} {l : Lvl} :
        TyRed S (d := d) (n := n) (.el (.cS1 l)) .s1
    | el_cSusp {d n : Nat} {a : Tm d n} :
        TyRed S (.el (.cSusp a)) (.susp (.el a))
    | el_cTrunc {d n : Nat} {a : Tm d n} :
        TyRed S (.el (.cTrunc a)) (.trunc (.el a))
    | el_cId {d n : Nat} {a a0 a1 : Tm d n} :
        TyRed S (.el (.cId a a0 a1)) (.id (.el a) a0 a1)
    | el_cQuot {d n : Nat} {a : Tm d n} {r : Tm d (n + 2)} :
        TyRed S (.el (.cQuot a r)) (.quot (.el a) (.el r))
    | el_cPushout {d n : Nat} {a b c f g : Tm d n} :
        TyRed S (.el (.cPushout a b c f g)) (.pushout (.el a) (.el b) (.el c) f g)
    | el_lift {d n : Nat} {a : Tm d n} :
        TyRed S (.el (.lift a)) (.el a)
    | glue_face {d n : Nat} {φ : Cof d} {T B : Ty d n} {e : Tm d n} :
        extCofSatBool DSub.id φ = true → TyRed S (.glue φ T e B) T

  /-- Open `defDecl`-only term weak-head reduction at arbitrary `(d, n)` under `Φ = []`.
      Strictly unfolds only transparent `defDecl` entries; never unfolds `opaqueDecl` or `axiomDecl`. -/
  inductive TmRed (S : Sig) : {d n : Nat} → Tm d n → Tm d n → Prop where
    | refl {d n : Nat} {t : Tm d n} : TmRed S t t
    | trans {d n : Nat} {t1 t2 t3 : Tm d n} : TmRed S t1 t2 → TmRed S t2 t3 → TmRed S t1 t3
    | const_def {d n : Nat} {c : DeclId} {ls : List Lvl} {A : Ty 0 0} {body : Tm 0 0} {u : Nat} :
        S.lookup c = some ⟨A, .defDecl body, u⟩ → ls.length = u →
        TmRed S (d := d) (n := n) (.const c ls) (body.lsubst ls).closedShift
    | ann_beta {d n : Nat} {t : Tm d n} {A : Ty d n} : TmRed S (.ann t A) t
    | app_step {d n : Nat} {f f' u : Tm d n} : TmRed S f f' → TmRed S (.app f u) (.app f' u)
    | pi_beta {d n : Nat} {A : Ty d n} {body : Tm d (n + 1)} {u : Tm d n} :
        TmRed S (.app (.lam A body) u) (body.tsubst1 u)
    | fst_step {d n : Nat} {p p' : Tm d n} : TmRed S p p' → TmRed S (.fst p) (.fst p')
    | sigma_fst {d n : Nat} {a b : Tm d n} : TmRed S (.fst (.pair a b)) a
    | snd_step {d n : Nat} {p p' : Tm d n} : TmRed S p p' → TmRed S (.snd p) (.snd p')
    | sigma_snd {d n : Nat} {a b : Tm d n} : TmRed S (.snd (.pair a b)) b
    | papp_step {d n : Nat} {p p' : Tm d n} {r : Dim d} : TmRed S p p' → TmRed S (.papp p r) (.papp p' r)
    | papp_plam {d n : Nat} {body : Tm (d + 1) n} {r : Dim d} :
        TmRed S (.papp (.plam body) r) (body.dsubst1 r)
    | boolRec_step {d n : Nat} {C : Ty d (n + 1)} {s s' u0 u1 : Tm d n} :
        TmRed S s s' → TmRed S (.boolRec C s u0 u1) (.boolRec C s' u0 u1)
    | boolRec_true {d n : Nat} {C : Ty d (n + 1)} {u0 u1 : Tm d n} :
        TmRed S (.boolRec C .true u0 u1) u0
    | boolRec_false {d n : Nat} {C : Ty d (n + 1)} {u0 u1 : Tm d n} :
        TmRed S (.boolRec C .false u0 u1) u1
    | natRec_step {d n : Nat} {C : Ty d (n + 1)} {z : Tm d n} {step : Tm d (n + 2)} {s s' : Tm d n} :
        TmRed S s s' → TmRed S (.natRec C z step s) (.natRec C z step s')
    | natRec_zero {d n : Nat} {C : Ty d (n + 1)} {z : Tm d n} {step : Tm d (n + 2)} :
        TmRed S (.natRec C z step .zero) z
    | natRec_succ {d n : Nat} {C : Ty d (n + 1)} {z : Tm d n} {step : Tm d (n + 2)} {k : Tm d n} :
        TmRed S (.natRec C z step (.succ k)) (step.tsubst2 k (.natRec C z step k))
    | natRec_natLit_zero {d n : Nat} {C : Ty d (n + 1)} {z : Tm d n} {step : Tm d (n + 2)} :
        TmRed S (.natRec C z step (.natLit 0)) z
    | natRec_natLit_succ {d n : Nat} {C : Ty d (n + 1)} {z : Tm d n} {step : Tm d (n + 2)} {k : Nat} :
        TmRed S (.natRec C z step (.natLit (k + 1)))
          (step.tsubst2 (.natLit k) (.natRec C z step (.natLit k)))
    | sumRec_step {d n : Nat} {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {s s' : Tm d n} :
        TmRed S s s' → TmRed S (.sumRec C u v s) (.sumRec C u v s')
    | sumRec_inl {d n : Nat} {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {a : Tm d n} :
        TmRed S (.sumRec C u v (.inl a)) (u.tsubst1 a)
    | sumRec_inr {d n : Nat} {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {b : Tm d n} :
        TmRed S (.sumRec C u v (.inr b)) (v.tsubst1 b)
    | listRec_step {d n : Nat} {C : Ty d (n + 1)} {z : Tm d n} {c : Tm d (n + 3)} {xs xs' : Tm d n} :
        TmRed S xs xs' → TmRed S (.listRec C z c xs) (.listRec C z c xs')
    | listRec_nil {d n : Nat} {C : Ty d (n + 1)} {z : Tm d n} {c : Tm d (n + 3)} :
        TmRed S (.listRec C z c .nil) z
    | listRec_cons {d n : Nat} {C : Ty d (n + 1)} {z : Tm d n} {c : Tm d (n + 3)} {h t : Tm d n} :
        TmRed S (.listRec C z c (.cons h t)) (c.tsubst3 h t (.listRec C z c t))
    | loop_zero {d n : Nat} : TmRed S (d := d) (n := n) (.loop .zero) .base
    | loop_one {d n : Nat} : TmRed S (d := d) (n := n) (.loop .one) .base
    | s1Rec_step {d n : Nat} {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n} {x x' : Tm d n} :
        TmRed S x x' → TmRed S (.s1Rec C b l x) (.s1Rec C b l x')
    | s1Rec_base {d n : Nat} {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n} :
        TmRed S (.s1Rec C b l .base) b
    | s1Rec_loop {d n : Nat} {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n} {r : Dim d} :
        TmRed S (.s1Rec C b l (.loop r)) (l.dsubst1 r)
    | s1Rec_fhcom {d n : Nat} {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n} :
        TmRed S (.s1Rec C b l (.fhcom .s1 r r' φ t a)) (s1RecFhcomReduct C b l r r' φ t a)
    | merid_zero {d n : Nat} {a : Tm d n} : TmRed S (.merid a .zero) .north
    | merid_one {d n : Nat} {a : Tm d n} : TmRed S (.merid a .one) .south
    | suspRec_step {d n : Nat} {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)} {x x' : Tm d n} :
        TmRed S x x' → TmRed S (.suspRec C nTerm sTerm m x) (.suspRec C nTerm sTerm m x')
    | suspRec_north {d n : Nat} {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)} :
        TmRed S (.suspRec C nTerm sTerm m .north) nTerm
    | suspRec_south {d n : Nat} {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)} :
        TmRed S (.suspRec C nTerm sTerm m .south) sTerm
    | suspRec_merid {d n : Nat} {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)}
        {a : Tm d n} {r : Dim d} :
        TmRed S (.suspRec C nTerm sTerm m (.merid a r)) ((m.dsubst1 r).tsubst1 a)
    | suspRec_fhcom {d n : Nat} {A0 : Ty d n} {C : Ty d (n + 1)} {nTerm sTerm : Tm d n}
        {m : Tm (d + 1) (n + 1)} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n} :
        TmRed S (.suspRec C nTerm sTerm m (.fhcom (.susp A0) r r' φ t a))
          (suspRecFhcomReduct A0 C nTerm sTerm m r r' φ t a)
    | coeSusp_refl {d n : Nat} {A : Ty (d + 1) n} {r : Dim d} {b : Tm d n} :
        TmRed S (.coeSusp A r r b) b
    | coeSusp_step {d n : Nat} {A : Ty (d + 1) n} {r r' : Dim d} {b b' : Tm d n} :
        TmRed S b b' → TmRed S (.coeSusp A r r' b) (.coeSusp A r r' b')
    | coeSusp_north {d n : Nat} {A : Ty (d + 1) n} {r r' : Dim d} :
        TmRed S (.coeSusp A r r' .north) .north
    | coeSusp_south {d n : Nat} {A : Ty (d + 1) n} {r r' : Dim d} :
        TmRed S (.coeSusp A r r' .south) .south
    | coeSusp_merid {d n : Nat} {A : Ty (d + 1) n} {r r' s : Dim d} {a : Tm d n} :
        TmRed S (.coeSusp A r r' (.merid a s)) (.merid (Tm.coe A r r' a) s)
    | coeSusp_fhcom {d n : Nat} {A : Ty (d + 1) n} {A0 : Ty d n} {r r' s s' : Dim d}
        {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n} :
        TmRed S (.coeSusp A r r' (.fhcom (.susp A0) s s' ψ v c))
          (coeSuspFhcomReduct A r r' s s' ψ v c)
    | squash_zero {d n : Nat} {x y : Tm d n} : TmRed S (.squash x y .zero) x
    | squash_one {d n : Nat} {x y : Tm d n} : TmRed S (.squash x y .one) y
    | truncRec_step {d n : Nat} {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq : Tm d n} {x x' : Tm d n} :
        TmRed S x x' → TmRed S (.truncRec C f sq x) (.truncRec C f sq x')
    | truncRec_inTrunc {d n : Nat} {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq a : Tm d n} :
        TmRed S (.truncRec C f sq (.inTrunc a)) (f.tsubst1 a)
    | truncRec_squash {d n : Nat} {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq x y : Tm d n} {r : Dim d} :
        TmRed S (.truncRec C f sq (.squash x y r)) (truncRecSquashReduct C f sq x y r)
    | truncRec_fhcom {d n : Nat} {A0 : Ty d n} {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq : Tm d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n} :
        TmRed S (.truncRec C f sq (.fhcom (.trunc A0) r r' φ t a))
          (truncRecFhcomReduct A0 C f sq r r' φ t a)
    | coeTrunc_refl {d n : Nat} {A : Ty (d + 1) n} {r : Dim d} {b : Tm d n} :
        TmRed S (.coeTrunc A r r b) b
    | coeTrunc_step {d n : Nat} {A : Ty (d + 1) n} {r r' : Dim d} {b b' : Tm d n} :
        TmRed S b b' → TmRed S (.coeTrunc A r r' b) (.coeTrunc A r r' b')
    | coeTrunc_inTrunc {d n : Nat} {A : Ty (d + 1) n} {r r' : Dim d} {a : Tm d n} :
        TmRed S (.coeTrunc A r r' (.inTrunc a)) (.inTrunc (Tm.coe A r r' a))
    | coeTrunc_squash {d n : Nat} {A : Ty (d + 1) n} {r r' s : Dim d} {x y : Tm d n} :
        TmRed S (.coeTrunc A r r' (.squash x y s))
          (.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) s)
    | coeTrunc_fhcom {d n : Nat} {A : Ty (d + 1) n} {A0 : Ty d n} {r r' s s' : Dim d}
        {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n} :
        TmRed S (.coeTrunc A r r' (.fhcom (.trunc A0) s s' ψ v c))
          (coeTruncFhcomReduct A r r' s s' ψ v c)
    | idRec_step {d n : Nat} {A : Ty d n} {a0 : Tm d n} {C : Ty d (n + 2)} {dTerm e e' : Tm d n} :
        TmRed S e e' → TmRed S (.idRec A a0 C dTerm e) (.idRec A a0 C dTerm e')
    | idRec_idIn {d n : Nat} {A : Ty d n} {a0 : Tm d n} {C : Ty d (n + 2)} {dTerm p : Tm d n}
        {φ : Cof d} :
        TmRed S (.idRec A a0 C dTerm (.idIn φ p)) (idRecIdInReduct A a0 C dTerm φ p)
    | idRec_fhcom {d n : Nat} {A A0 : Ty d n} {a0 a0' a1' : Tm d n} {C : Ty d (n + 2)}
        {dTerm : Tm d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n} :
        TmRed S (.idRec A a0 C dTerm (.fhcom (.id A0 a0' a1') r r' φ t a))
          (idRecFhcomReduct A a0 a1' C dTerm r r' φ t a)
    | coeId_refl {d n : Nat} {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r : Dim d} {b : Tm d n} :
        TmRed S (.coeId A a0 a1 r r b) b
    | coeId_step {d n : Nat} {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {b b' : Tm d n} :
        TmRed S b b' → TmRed S (.coeId A a0 a1 r r' b) (.coeId A a0 a1 r r' b')
    | coeId_idIn {d n : Nat} {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d}
        {φ : Cof d} {p : Tm d n} :
        TmRed S (.coeId A a0 a1 r r' (.idIn φ p)) (coeIdIdInReduct A a0 a1 r r' φ p)
    | coeId_fhcom {d n : Nat} {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n}
        {A0 : Ty d n} {a0' a1' : Tm d n} {r r' s s' : Dim d}
        {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n} :
        TmRed S (.coeId A a0 a1 r r' (.fhcom (.id A0 a0' a1') s s' ψ v c))
          (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c)
    | quotEq_zero {d n : Nat} {a0 a1 rel : Tm d n} :
        TmRed S (.quotEq a0 a1 rel .zero) (.quotIn a0)
    | quotEq_one {d n : Nat} {a0 a1 rel : Tm d n} :
        TmRed S (.quotEq a0 a1 rel .one) (.quotIn a1)
    | quotTrunc_r0 {d n : Nat} {x y p q : Tm d n} {s : Dim d} :
        TmRed S (.quotTrunc x y p q .zero s) (.papp p s)
    | quotTrunc_r1 {d n : Nat} {x y p q : Tm d n} {s : Dim d} :
        TmRed S (.quotTrunc x y p q .one s) (.papp q s)
    | quotTrunc_s0 {d n : Nat} {x y p q : Tm d n} {r : Dim d} :
        TmRed S (.quotTrunc x y p q r .zero) x
    | quotTrunc_s1 {d n : Nat} {x y p q : Tm d n} {r : Dim d} :
        TmRed S (.quotTrunc x y p q r .one) y
    | quotRec_step {d n : Nat} {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr x x' : Tm d n} :
        TmRed S x x' → TmRed S (.quotRec C f eq tr x) (.quotRec C f eq tr x')
    | quotRec_quotIn {d n : Nat} {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr a : Tm d n} :
        TmRed S (.quotRec C f eq tr (.quotIn a)) (f.tsubst1 a)
    | quotRec_quotEq {d n : Nat} {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr a0 a1 rel : Tm d n}
        {r : Dim d} :
        TmRed S (.quotRec C f eq tr (.quotEq a0 a1 rel r)) (quotRecEqReduct eq a0 a1 rel r)
    | quotRec_quotTrunc {d n : Nat} {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr x y p q : Tm d n}
        {r s : Dim d} :
        TmRed S (.quotRec C f eq tr (.quotTrunc x y p q r s))
          (quotRecTruncReduct C f eq tr x y p q r s)
    | quotRec_fhcom {d n : Nat} {A0 : Ty d n} {R0 : Ty d (n + 2)} {C : Ty d (n + 1)}
        {f : Tm d (n + 1)} {eq tr : Tm d n} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {a : Tm d n} :
        TmRed S (.quotRec C f eq tr (.fhcom (.quot A0 R0) r r' φ t a))
          (quotRecFhcomReduct A0 R0 C f eq tr r r' φ t a)
    | coeQuot_refl {d n : Nat} {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r : Dim d} {b : Tm d n} :
        TmRed S (.coeQuot A R r r b) b
    | coeQuot_step {d n : Nat} {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' : Dim d}
        {b b' : Tm d n} :
        TmRed S b b' → TmRed S (.coeQuot A R r r' b) (.coeQuot A R r r' b')
    | coeQuot_quotIn {d n : Nat} {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' : Dim d}
        {a : Tm d n} :
        TmRed S (.coeQuot A R r r' (.quotIn a)) (.quotIn (Tm.coe A r r' a))
    | coeQuot_quotEq {d n : Nat} {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' s : Dim d}
        {a0 a1 rel : Tm d n} :
        TmRed S (.coeQuot A R r r' (.quotEq a0 a1 rel s))
          (coeQuotEqReduct A R r r' a0 a1 rel s)
    | coeQuot_quotTrunc {d n : Nat} {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)}
        {t0 t1 r s : Dim d} {x y p q : Tm d n} :
        TmRed S (.coeQuot A R t0 t1 (.quotTrunc x y p q r s))
          (coeQuotTruncReduct A R t0 t1 x y p q r s)
    | coeQuot_fhcom {d n : Nat} {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)}
        {A0 : Ty d n} {R0 : Ty d (n + 2)} {r r' s s' : Dim d}
        {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n} :
        TmRed S (.coeQuot A R r r' (.fhcom (.quot A0 R0) s s' ψ v c))
          (coeQuotFhcomReduct A R r r' s s' ψ v c)
    | glueP_zero {d n : Nat} {f g c : Tm d n} :
        TmRed S (.glueP f g c .zero) (.inlP (.app f c))
    | glueP_one {d n : Nat} {f g c : Tm d n} :
        TmRed S (.glueP f g c .one) (.inrP (.app g c))
    | pushoutRec_step {d n : Nat} {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)}
        {x x' : Tm d n} :
        TmRed S x x' → TmRed S (.pushoutRec M fl fr fg x) (.pushoutRec M fl fr fg x')
    | pushoutRec_inlP {d n : Nat} {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)}
        {a : Tm d n} :
        TmRed S (.pushoutRec M fl fr fg (.inlP a)) (fl.tsubst1 a)
    | pushoutRec_inrP {d n : Nat} {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)}
        {b : Tm d n} :
        TmRed S (.pushoutRec M fl fr fg (.inrP b)) (fr.tsubst1 b)
    | pushoutRec_glueP {d n : Nat} {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)}
        {f g c : Tm d n} {r : Dim d} :
        TmRed S (.pushoutRec M fl fr fg (.glueP f g c r)) ((fg.dsubst1 r).tsubst1 c)
    | pushoutRec_fhcom {d n : Nat} {A0 B0 C0 : Ty d n} {f0 g0 : Tm d n} {M : Ty d (n + 1)}
        {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {a : Tm d n} :
        TmRed S (.pushoutRec M fl fr fg (.fhcom (.pushout A0 B0 C0 f0 g0) r r' φ t a))
          (pushoutRecFhcomReduct A0 B0 C0 f0 g0 M fl fr fg r r' φ t a)
    | coePushout_refl {d n : Nat} {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n}
        {r : Dim d} {b : Tm d n} :
        TmRed S (.coePushout A B C f g r r b) b
    | coePushout_step {d n : Nat} {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n}
        {r r' : Dim d} {b b' : Tm d n} :
        TmRed S b b' → TmRed S (.coePushout A B C f g r r' b) (.coePushout A B C f g r r' b')
    | coePushout_inlP {d n : Nat} {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n}
        {r r' : Dim d} {a : Tm d n} :
        TmRed S (.coePushout A B C f g r r' (.inlP a)) (.inlP (Tm.coe A r r' a))
    | coePushout_inrP {d n : Nat} {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n}
        {r r' : Dim d} {b : Tm d n} :
        TmRed S (.coePushout A B C f g r r' (.inrP b)) (.inrP (Tm.coe B r r' b))
    | coePushout_glueP {d n : Nat} {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n}
        {f0 g0 c : Tm d n} {r r' s : Dim d} :
        TmRed S (.coePushout A B C f g r r' (.glueP f0 g0 c s))
          (coePushoutGlueReduct A B C f g r r' c s)
    | coePushout_fhcom {d n : Nat} {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n}
        {A0 B0 C0 : Ty d n} {f0 g0 : Tm d n} {r r' s s' : Dim d}
        {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n} :
        TmRed S (.coePushout A B C f g r r' (.fhcom (.pushout A0 B0 C0 f0 g0) s s' ψ v c))
          (coePushoutFhcomReduct A B C f g r r' s s' ψ v c)
    | split_l {d n : Nat} {φ ψ : Cof d} {t u : Tm d n} :
        extCofSatBool DSub.id φ = true → TmRed S (.split φ t ψ u) t
    | split_r {d n : Nat} {φ ψ : Cof d} {t u : Tm d n} :
        extCofSatBool DSub.id ψ = true → TmRed S (.split φ t ψ u) u
    | lift_step {d n : Nat} {a a' : Tm d n} : TmRed S a a' → TmRed S (.lift a) (.lift a')
    | lift_cEmpty {d n : Nat} {l : Lvl} : TmRed S (d := d) (n := n) (.lift (.cEmpty l)) (.cEmpty (.succ l))
    | lift_cUnit {d n : Nat} {l : Lvl} : TmRed S (d := d) (n := n) (.lift (.cUnit l)) (.cUnit (.succ l))
    | lift_cBool {d n : Nat} {l : Lvl} : TmRed S (d := d) (n := n) (.lift (.cBool l)) (.cBool (.succ l))
    | lift_cNat {d n : Nat} {l : Lvl} : TmRed S (d := d) (n := n) (.lift (.cNat l)) (.cNat (.succ l))
    | lift_cU {d n : Nat} {l j : Lvl} : TmRed S (d := d) (n := n) (.lift (.cU l j)) (.cU (.succ l) j)
    | lift_cSum {d n : Nat} {a b : Tm d n} :
        TmRed S (.lift (.cSum a b)) (.cSum (.lift a) (.lift b))
    | lift_cPi {d n : Nat} {a : Tm d n} {b : Tm d (n + 1)} :
        TmRed S (.lift (.cPi a b)) (.cPi (.lift a) (.lift b))
    | lift_cSigma {d n : Nat} {a : Tm d n} {b : Tm d (n + 1)} :
        TmRed S (.lift (.cSigma a b)) (.cSigma (.lift a) (.lift b))
    | lift_cPathP {d n : Nat} {a : Tm (d + 1) n} {a0 a1 : Tm d n} :
        TmRed S (.lift (.cPathP a a0 a1)) (.cPathP (.lift a) a0 a1)
    | lift_cGlue {d n : Nat} {φ : Cof d} {t e b : Tm d n} :
        TmRed S (.lift (.cGlue φ t e b)) (.cGlue φ (.lift t) e (.lift b))
    | lift_cList {d n : Nat} {a : Tm d n} :
        TmRed S (.lift (.cList a)) (.cList (.lift a))
    | lift_cS1 {d n : Nat} {l : Lvl} :
        TmRed S (d := d) (n := n) (.lift (.cS1 l)) (.cS1 (.succ l))
    | lift_cSusp {d n : Nat} {a : Tm d n} :
        TmRed S (.lift (.cSusp a)) (.cSusp (.lift a))
    | lift_cTrunc {d n : Nat} {a : Tm d n} :
        TmRed S (.lift (.cTrunc a)) (.cTrunc (.lift a))
    | lift_cId {d n : Nat} {a a0 a1 : Tm d n} :
        TmRed S (.lift (.cId a a0 a1)) (.cId (.lift a) a0 a1)
    | lift_cQuot {d n : Nat} {a : Tm d n} {r : Tm d (n + 2)} :
        TmRed S (.lift (.cQuot a r)) (.cQuot (.lift a) (.lift r))
    | lift_cPushout {d n : Nat} {a b c f g : Tm d n} :
        TmRed S (.lift (.cPushout a b c f g)) (.cPushout (.lift a) (.lift b) (.lift c) f g)
    | cGlue_face {d n : Nat} {φ : Cof d} {t e b : Tm d n} :
        extCofSatBool DSub.id φ = true → TmRed S (.cGlue φ t e b) t
    | glueTm_face {d n : Nat} {φ : Cof d} {T B : Ty d n} {e u a : Tm d n} :
        extCofSatBool DSub.id φ = true → TmRed S (.glueTm φ T e B u a) u
    | unglue_step {d n : Nat} {φ : Cof d} {e g g' : Tm d n} {B : Ty d n} :
        TmRed S g g' → TmRed S (.unglue φ e B g) (.unglue φ e B g')
    | unglue_face {d n : Nat} {φ : Cof d} {e g : Tm d n} {B : Ty d n} :
        extCofSatBool DSub.id φ = true → TmRed S (.unglue φ e B g) (.app (.fst e) g)
    | unglue_beta {d n : Nat} {φ : Cof d} {T B : Ty d n} {e u a : Tm d n} :
        TmRed S (.unglue φ e B (.glueTm φ T e B u a)) a
    | com_ty_step {d n : Nat} {A A' : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {b : Tm d n} :
        TyRed S A A' → TmRed S (.com A r r' φ t b) (.com A' r r' φ t b)
    | com_refl {d n : Nat} {A : Ty (d + 1) n} {r : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.com A r r φ t b) b
    | com_face {d n : Nat} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {b : Tm d n} :
        extCofSatBool DSub.id φ = true → TmRed S (.com A r r' φ t b) (t.dsubst1 r')
    | com_u {d n : Nat} {l : Lvl} {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.com (.u l) r r' α t b) (comUReduct r r' α t b)
    | com_glue {d n : Nat} {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.com (.glue α T e B) r r' φ t b) (comGlueReduct α T e B r r' φ t b)
    | com_pi {d n : Nat} {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b)
    | com_sigma {d n : Nat} {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b)
    | com_s1 {d n : Nat} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.com .s1 r r' φ t b) (.fhcom .s1 r r' φ t b)
    | com_susp {d n : Nat} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.com (.susp A) r r' φ t b) (comSuspReduct A r r' φ t b)
    | com_trunc {d n : Nat} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.com (.trunc A) r r' φ t b) (comTruncReduct A r r' φ t b)
    | com_id {d n : Nat} {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.com (.id A a0 a1) r r' φ t b) (comIdReduct A a0 a1 r r' φ t b)
    | com_quot {d n : Nat} {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.com (.quot A R) r r' φ t b) (comQuotReduct A R r r' φ t b)
    | com_pushout {d n : Nat} {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.com (.pushout A B C f g) r r' φ t b) (comPushoutReduct A B C f g r r' φ t b)
    | fhcom_refl {d n : Nat} {A : Ty d n} {r : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {b : Tm d n} :
        TmRed S (.fhcom A r r φ t b) b
    | fhcom_face {d n : Nat} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) n} {b : Tm d n} :
        extCofSatBool DSub.id φ = true → TmRed S (.fhcom A r r' φ t b) (t.dsubst1 r')
end

/-! ### 3a. Soundness of `TyRed` / `TmRed` (`TyEq` / `TmEq` + Subject Reduction) -/

private theorem tyWf_inv_sum' {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
    TyWf S Φ Γ (.sum A B) → TyWf S Φ Γ A ∧ TyWf S Φ Γ B
  | .sum hA hB => ⟨hA, hB⟩

private theorem tyWf_inv_pi' {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.pi A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .pi hA hB => ⟨hA, hB⟩

private theorem tyWf_inv_sigma' {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.sigma A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .sigma hA hB => ⟨hA, hB⟩

set_option maxHeartbeats 800000 in
mutual
  theorem TyRed.sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
      {A A' : Ty d n} (hred : TyRed S A A') (hA : TyWf S [] Γ A) :
      TyEq S [] Γ A A' ∧ TyWf S [] Γ A' := by
    match hred with
    | .refl => exact ⟨.refl hA, hA⟩
    | .trans h1 h2 =>
        obtain ⟨he1, hB⟩ := TyRed.sound hSig h1 hA
        obtain ⟨he2, hC⟩ := TyRed.sound hSig h2 hB
        exact ⟨he1.trans he2, hC⟩
    | .sum h1 h2 =>
        obtain ⟨hA1, hA2⟩ := tyWf_inv_sum' hA
        obtain ⟨he1, _⟩ := TyRed.sound hSig h1 hA1
        obtain ⟨he2, _⟩ := TyRed.sound hSig h2 hA2
        have hEq := TyEq.sum he1 he2
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .pi h1 h2 =>
        obtain ⟨hA1, hB1⟩ := tyWf_inv_pi' hA
        obtain ⟨he1, _⟩ := TyRed.sound hSig h1 hA1
        obtain ⟨he2, _⟩ := TyRed.sound hSig h2 hB1
        have hEq := TyEq.pi hA1 he1 he2
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .sigma h1 h2 =>
        obtain ⟨hA1, hB1⟩ := tyWf_inv_sigma' hA
        obtain ⟨he1, _⟩ := TyRed.sound hSig h1 hA1
        obtain ⟨he2, _⟩ := TyRed.sound hSig h2 hB1
        have hEq := TyEq.sigma hA1 he1 he2
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .list h1 =>
        have hA1 := hA.inv_list
        obtain ⟨he1, _⟩ := TyRed.sound hSig h1 hA1
        have hEq := TyEq.list he1
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .susp h1 =>
        have hA1 := hA.inv_susp
        obtain ⟨he1, _⟩ := TyRed.sound hSig h1 hA1
        have hEq := TyEq.susp he1
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .trunc h1 =>
        have hA1 := hA.inv_trunc
        obtain ⟨he1, _⟩ := TyRed.sound hSig h1 hA1
        have hEq := TyEq.trunc he1
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .quot h1 h2 =>
        obtain ⟨hA1, hR1⟩ := hA.inv_quot
        obtain ⟨he1, _⟩ := TyRed.sound hSig h1 hA1
        obtain ⟨he2, _⟩ := TyRed.sound hSig h2 hR1
        have hEq := TyEq.quot hA1 he1 he2
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .pushout h1 h2 h3 h4 h5 =>
        obtain ⟨hA1, hB1, hC1, hf1, hg1⟩ := hA.inv_pushout
        obtain ⟨he1, _⟩ := TyRed.sound hSig h1 hA1
        obtain ⟨he2, _⟩ := TyRed.sound hSig h2 hB1
        obtain ⟨he3, _⟩ := TyRed.sound hSig h3 hC1
        obtain ⟨he4, _⟩ := TmRed.sound hSig h4 hf1
        obtain ⟨he5, _⟩ := TmRed.sound hSig h5 hg1
        have hEq := TyEq.pushout he1 he2 he3 he4 he5
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cong hr =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨hae, _⟩ := TmRed.sound hSig hr ha
        have hEq := TyEq.el_cong hae
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cEmpty (l := l0) =>
        obtain ⟨l, ha⟩ := hA.inv_el
        have hEq := TyEq.el_cEmpty l0 ha.ctxWf
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cUnit (l := l0) =>
        obtain ⟨l, ha⟩ := hA.inv_el
        have hEq := TyEq.el_cUnit l0 ha.ctxWf
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cBool (l := l0) =>
        obtain ⟨l, ha⟩ := hA.inv_el
        have hEq := TyEq.el_cBool l0 ha.ctxWf
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cNat (l := l0) =>
        obtain ⟨l, ha⟩ := hA.inv_el
        have hEq := TyEq.el_cNat l0 ha.ctxWf
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cU =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨hjl, _⟩ := ha.inv_cU hSig
        have hEq := TyEq.el_cU hjl ha.ctxWf
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cSum =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l1, l2, hx, hy, _⟩ := ha.inv_cSum hSig
        have hEq := TyEq.el_cSum hx hy
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cPi =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l1, l2, hx, hy, _⟩ := ha.inv_cPi hSig
        have hEq := TyEq.el_cPi hx hy
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cSigma =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l1, l2, hx, hy, _⟩ := ha.inv_cSigma hSig
        have hEq := TyEq.el_cSigma hx hy
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cPathP =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l', hx, h0, h1, _⟩ := ha.inv_cPathP hSig
        have hEq := TyEq.el_cPathP hx h0 h1
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cGlue =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l', ht, hb, he, _⟩ := ha.inv_cGlue hSig
        have hEq := TyEq.el_cGlue ht hb he
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cList =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l', hx, _⟩ := ha.inv_cList hSig
        have hEq := TyEq.el_cList hx
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cS1 (l := l') =>
        have hEq := TyEq.el_cS1 l' hA.ctxWf
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cSusp =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l', hx, _⟩ := ha.inv_cSusp hSig
        have hEq := TyEq.el_cSusp hx
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cTrunc =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l', hx, _⟩ := ha.inv_cTrunc hSig
        have hEq := TyEq.el_cTrunc hx
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cId =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l', hx, h0, h1, _⟩ := ha.inv_cId hSig
        have hEq := TyEq.el_cId hx h0 h1
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cQuot =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l1, l2, hx, hr, _⟩ := ha.inv_cQuot hSig
        have hEq := TyEq.el_cQuot hx hr
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_cPushout =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l1, l2, l3, hx, hy, hz, hf, hg, _⟩ := ha.inv_cPushout hSig
        have hEq := TyEq.el_cPushout hx hy hz hf hg
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .el_lift =>
        obtain ⟨l, ha⟩ := hA.inv_el
        obtain ⟨l', hx, _⟩ := ha.inv_lift hSig
        have hEq := TyEq.el_lift hx
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩
    | .glue_face hφ =>
        obtain ⟨hT, hB, he⟩ := hA.inv_glue
        have hEq := TyEq.glue_face (extCofSatBool_id_sound hφ) hT hB he
        exact ⟨hEq, (hEq.tyWfs hSig).2⟩

  theorem TmRed.sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
      {t t' : Tm d n} {T : Ty d n} (hred : TmRed S t t') (ht : HasType S [] Γ t T) :
      TmEq S [] Γ t t' T ∧ HasType S [] Γ t' T := by
    match hred with
    | .refl => exact ⟨.refl ht, ht⟩
    | .trans h1 h2 =>
        obtain ⟨he1, ht2⟩ := TmRed.sound hSig h1 ht
        obtain ⟨he2, ht3⟩ := TmRed.sound hSig h2 ht2
        exact ⟨he1.trans he2, ht3⟩
    | .const_def hc hlen =>
        obtain ⟨decl, hc', _, hEq⟩ := ht.inv_const hSig
        rw [hc] at hc'; injection hc' with hd; subst hd
        have hteq := (TmEq.const_delta ht.ctxWf hc hlen).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .ann_beta =>
        obtain ⟨hA, ht', hEq⟩ := ht.inv_ann hSig
        have hteq := (TmEq.ann_beta hA ht').conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .app_step hr =>
        obtain ⟨A, B, hf, hu, hEq⟩ := ht.inv_app hSig
        obtain ⟨hfe, _⟩ := TmRed.sound hSig hr hf
        have hteq := (TmEq.app_cong hfe (.refl hu)).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .pi_beta =>
        obtain ⟨A, B, hf, hu, hEq⟩ := ht.inv_app hSig
        obtain ⟨B', hA', hbody, hpi⟩ := hf.inv_lam hSig
        obtain ⟨hA'A, hB'B⟩ := hpi.pi_inj hSig
        have hu' : HasType S [] Γ _ _ := .conv hu hA'A.sym
        have hbeta := TmEq.pi_beta hA' hbody hu'
        have hBsub := hB'B.tsubst1 ht.ctxWf hu'
        have hteq := (hbeta.conv hBsub).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .fst_step hr =>
        obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
        obtain ⟨hpe, _⟩ := TmRed.sound hSig hr hp
        have hteq := (TmEq.fst_cong hpe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .sigma_fst =>
        obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
        obtain ⟨A', B', hA', hB', ht1, ht2, hsig⟩ := hp.inv_pair hSig
        obtain ⟨hA'A, _⟩ := hsig.sigma_inj hSig
        have hteq := ((TmEq.sigma_fst_beta hA' hB' ht1 ht2).conv hA'A).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .snd_step hr =>
        obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
        obtain ⟨hpe, _⟩ := TmRed.sound hSig hr hp
        have hteq := (TmEq.snd_cong hpe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .sigma_snd =>
        obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
        obtain ⟨A', B', hA', hB', ht1, ht2, hsig⟩ := hp.inv_pair hSig
        obtain ⟨hA'A, hB'B⟩ := hsig.sigma_inj hSig
        have hbeta := TmEq.sigma_snd_beta hA' hB' ht1 ht2
        have hBsub1 := hB'B.tsubst1 ht.ctxWf ht1
        have hBwf := (tyWf_inv_sigma' (hp.tyWf hSig)).2
        have hfstEq := (TmEq.sigma_fst_beta hA' hB' ht1 ht2).conv hA'A
        have hBsub2 := (TyEq.tsubst1_cong ht.ctxWf hBwf (.fst hp) hfstEq).sym
        have hteq := ((hbeta.conv hBsub1).conv hBsub2).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .papp_step hr =>
        obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
        obtain ⟨hpe, _⟩ := TmRed.sound hSig hr hp
        have hteq := (TmEq.papp_cong hpe (.refl _)).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .papp_plam (r := r0) =>
        obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
        obtain ⟨A', a0', a1', hA', hbody, h0, h1, hpath⟩ := hp.inv_plam hSig
        have hA'A := hpath.pathP_inj hSig
        have hbeta := TmEq.papp_plam r0 hA' hbody h0 h1
        have hteq := (hbeta.conv (hA'A.dsubst1 r0)).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .boolRec_step hr =>
        obtain ⟨hC, hscr, h0, h1, hEq⟩ := ht.inv_boolRec hSig
        obtain ⟨hse, _⟩ := TmRed.sound hSig hr hscr
        have hteq := (TmEq.boolRec_cong (.refl hC) hse (.refl h0) (.refl h1)).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .boolRec_true =>
        obtain ⟨hC, _, h0, h1, hEq⟩ := ht.inv_boolRec hSig
        have hteq := (TmEq.boolRec_true hC h0 h1).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .boolRec_false =>
        obtain ⟨hC, _, h0, h1, hEq⟩ := ht.inv_boolRec hSig
        have hteq := (TmEq.boolRec_false hC h0 h1).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .natRec_step hr =>
        obtain ⟨hC, hz, hs, hscr, hEq⟩ := ht.inv_natRec hSig
        obtain ⟨hse, _⟩ := TmRed.sound hSig hr hscr
        have hteq := (TmEq.natRec_cong hC (.refl hC) (.refl hz) (.refl hs) hse).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .natRec_zero =>
        obtain ⟨hC, hz, hs, _, hEq⟩ := ht.inv_natRec hSig
        have hteq := (TmEq.natRec_zero hC hz hs).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .natRec_succ =>
        obtain ⟨hC, hz, hs, hscr, hEq⟩ := ht.inv_natRec hSig
        obtain ⟨hk, _⟩ := hscr.inv_succ hSig
        have hteq := (TmEq.natRec_succ hC hz hs hk).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .natRec_natLit_zero =>
        -- `natLit 0` is `zero` under `natRec_cong`, then the β rule (`M10.0n`)
        obtain ⟨hC, hz, hs, hscr, hEq⟩ := ht.inv_natRec hSig
        have hΓ := hscr.ctxWf
        have hLit := TmEq.natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_zero hΓ)
        have hCz :=
          (TyEq.tsubst1_cong hΓ hC (.natLit 0 hΓ) (.natLit_zero hΓ)).sym
        have hteq := (hLit.trans ((TmEq.natRec_zero hC hz hs).conv hCz)).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .natRec_natLit_succ (k := k) =>
        obtain ⟨hC, hz, hs, hscr, hEq⟩ := ht.inv_natRec hSig
        have hΓ := hscr.ctxWf
        have hLit := TmEq.natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_succ k hΓ)
        have hCs :=
          (TyEq.tsubst1_cong hΓ hC (.natLit (k + 1) hΓ) (.natLit_succ k hΓ)).sym
        have hteq := (hLit.trans ((TmEq.natRec_succ hC hz hs (.natLit k hΓ)).conv hCs)).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .sumRec_step hr =>
        obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
        obtain ⟨hse, _⟩ := TmRed.sound hSig hr hscr
        have hteq := (TmEq.sumRec_cong hA hB (.refl hC) (.refl hu) (.refl hv) hse).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .sumRec_inl =>
        obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
        obtain ⟨_, _, _, _, ha, hsum⟩ := hscr.inv_inl hSig
        have hteq := (TmEq.sumRec_inl hA hB hC hu hv (.conv ha (hsum.sum_inj hSig).1)).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .sumRec_inr =>
        obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
        obtain ⟨_, _, _, _, hb, hsum⟩ := hscr.inv_inr hSig
        have hteq := (TmEq.sumRec_inr hA hB hC hu hv (.conv hb (hsum.sum_inj hSig).2)).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .listRec_step hr =>
        obtain ⟨A, hA, hC, hz, hc, hscr, hEq⟩ := ht.inv_listRec hSig
        obtain ⟨hse, _⟩ := TmRed.sound hSig hr hscr
        have hteq := (TmEq.listRec_cong hA hC (.refl hC) (.refl hz) (.refl hc) hse).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .listRec_nil =>
        obtain ⟨A, hA, hC, hz, hc, _, hEq⟩ := ht.inv_listRec hSig
        have hteq := (TmEq.listRec_nil hA hC hz hc).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .listRec_cons =>
        obtain ⟨A, hA, hC, hz, hc, hscr, hEq⟩ := ht.inv_listRec hSig
        obtain ⟨_, _, hh, htl, hlist⟩ := hscr.inv_cons hSig
        have hteq := (TmEq.listRec_cons hA hC hz hc (.conv hh hlist.list_inj) (.conv htl hlist)).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .loop_zero =>
        have hEq := ht.inv_loop hSig
        have hteq := (TmEq.loop_zero ht.ctxWf).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .loop_one =>
        have hEq := ht.inv_loop hSig
        have hteq := (TmEq.loop_one ht.ctxWf).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .s1Rec_step hr =>
        obtain ⟨hC, hb, hl, hl0, hl1, hx, hEq⟩ := ht.inv_s1Rec hSig
        obtain ⟨hxe, _⟩ := TmRed.sound hSig hr hx
        have hteq := (TmEq.s1Rec_cong hC (.refl hC) (.refl hb) (.refl hl) hl0 hl1 hxe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .s1Rec_base =>
        obtain ⟨hC, hb, hl, hl0, hl1, _, hEq⟩ := ht.inv_s1Rec hSig
        have hteq := (TmEq.s1Rec_base hC hb hl hl0 hl1).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .s1Rec_loop =>
        obtain ⟨hC, hb, hl, hl0, hl1, _, hEq⟩ := ht.inv_s1Rec hSig
        have hteq := (TmEq.s1Rec_loop _ hC hb hl hl0 hl1).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .s1Rec_fhcom =>
        obtain ⟨hC, hb, hl, hl0, hl1, hx, hEq⟩ := ht.inv_s1Rec hSig
        obtain ⟨_, _, ht1, ha1, hbd1, _⟩ := hx.inv_fhcom hSig
        have hteq := (TmEq.s1Rec_fhcom hC hb hl hl0 hl1 ht1 ha1 hbd1).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .merid_zero =>
        obtain ⟨A, _, ha, hEq⟩ := ht.inv_merid hSig
        have hteq := (TmEq.merid_zero ha).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .merid_one =>
        obtain ⟨A, _, ha, hEq⟩ := ht.inv_merid hSig
        have hteq := (TmEq.merid_one ha).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .suspRec_step hr =>
        obtain ⟨A, hA, hC, hn, hs, hm, hm0, hm1, hx, hEq⟩ := ht.inv_suspRec hSig
        obtain ⟨hxe, _⟩ := TmRed.sound hSig hr hx
        have hteq := (TmEq.suspRec_cong hA hC (.refl hC) (.refl hn) (.refl hs) (.refl hm) hm0 hm1 hxe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .suspRec_north =>
        obtain ⟨A, hA, hC, hn, hs, hm, hm0, hm1, _, hEq⟩ := ht.inv_suspRec hSig
        have hteq := (TmEq.suspRec_north hA hC hn hs hm hm0 hm1).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .suspRec_south =>
        obtain ⟨A, hA, hC, hn, hs, hm, hm0, hm1, _, hEq⟩ := ht.inv_suspRec hSig
        have hteq := (TmEq.suspRec_south hA hC hn hs hm hm0 hm1).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .suspRec_merid =>
        obtain ⟨A, hA, hC, hn, hs, hm, hm0, hm1, hx, hEq⟩ := ht.inv_suspRec hSig
        obtain ⟨A0, _, ha0, hSuspEq⟩ := hx.inv_merid hSig
        have ha : HasType S [] _ _ A := .conv ha0 hSuspEq.susp_inj
        have hteq := (TmEq.suspRec_merid _ hA hC hn hs hm hm0 hm1 ha).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .suspRec_fhcom =>
        obtain ⟨A, hA, hC, hn, hs, hm, hm0, hm1, hx, hEq⟩ := ht.inv_suspRec hSig
        obtain ⟨_, hSuspA0, ht1, ha1, hbd1, hSuspEq⟩ := hx.inv_fhcom hSig
        have hA0 := hSuspA0.inv_susp
        have hA0A := hSuspEq.susp_inj
        have hC0 := hC.ctxConv1 (.susp hA0) hSuspEq
        have hm' := hm.ctxConv1 hA0.dshift hA0A.dshift
        have hm0' := hm0.ctxConv1 hA0 hA0A
        have hm1' := hm1.ctxConv1 hA0 hA0A
        have hteq := (TmEq.suspRec_fhcom hA0 hC0 hn hs hm' hm0' hm1' ht1 ha1 hbd1).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeSusp_refl =>
        obtain ⟨hA, hb, hEq⟩ := ht.inv_coeSusp hSig
        have hteq := (TmEq.coeSusp_refl (.refl _) hA hb).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeSusp_step hr =>
        obtain ⟨hA, hb, hEq⟩ := ht.inv_coeSusp hSig
        obtain ⟨hbe, _⟩ := TmRed.sound hSig hr hb
        have hteq := (TmEq.coeSusp_cong (.refl hA) (.refl _) (.refl _) hbe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeSusp_north (r := r0) =>
        obtain ⟨hA, _, hEq⟩ := ht.inv_coeSusp hSig
        have hteq := (TmEq.coeSusp_north (r := r0) hA).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeSusp_south (r := r0) =>
        obtain ⟨hA, _, hEq⟩ := ht.inv_coeSusp hSig
        have hteq := (TmEq.coeSusp_south (r := r0) hA).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeSusp_merid (s := s0) =>
        obtain ⟨hA, hb, hEq⟩ := ht.inv_coeSusp hSig
        obtain ⟨A0, _, ha0, hSuspEq⟩ := hb.inv_merid hSig
        have ha := HasType.conv ha0 hSuspEq.susp_inj
        have hteq := (TmEq.coeSusp_merid (s := s0) hA ha).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeSusp_fhcom (A := A1) (A0 := A0) (r := r0) (r' := r'0) (s := s0) (s' := s'0) (ψ := ψ0) (v := v0) (c := c0) =>
        obtain ⟨hA, hb, hEq⟩ := ht.inv_coeSusp hSig
        obtain ⟨_, _, hv, hc, hbd, hSuspEq⟩ := hb.inv_fhcom hSig
        have hfhEq : TmEq S [] _ (.fhcom (.susp A0) s0 s'0 ψ0 v0 c0)
            (.fhcom (.susp (A1.dsubst1 r0)) s0 s'0 ψ0 v0 c0) (.susp (A1.dsubst1 r0)) :=
          .conv (.fhcom_cong rfl rfl hSuspEq (.refl s0) (.refl s'0) ⟨.head [] _, .head [] _⟩
            (.refl hv) (.refl hc) hbd) hSuspEq
        have hstep1 := TmEq.coeSusp_cong (.refl hA) (.refl r0) (.refl r'0) hfhEq
        have hv' : HasType S [ψ0.dshift] _ v0 (Ty.susp (A1.dsubst1 r0)).dshift :=
          .conv hv (hSuspEq.dshift.faceCons _)
        have hc' : HasType S [] _ c0 (.susp (A1.dsubst1 r0)) := .conv hc hSuspEq
        have hbd' : TmEq S [ψ0] _ (v0.dsubst1 s0) c0 (.susp (A1.dsubst1 r0)) := .conv hbd (hSuspEq.faceCons _)
        have hstep2 := TmEq.coeSusp_fhcom (r' := r'0) (s' := s'0) hA hv' hc' hbd'
        have hteq := (hstep1.trans hstep2).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .squash_zero =>
        obtain ⟨A, _, hx, hy, hEq⟩ := ht.inv_squash hSig
        have hteq := (TmEq.squash_zero hx hy).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .squash_one =>
        obtain ⟨A, _, hx, hy, hEq⟩ := ht.inv_squash hSig
        have hteq := (TmEq.squash_one hx hy).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .truncRec_step hr =>
        obtain ⟨A, hA, hC, hf, hsq, hx, hEq⟩ := ht.inv_truncRec hSig
        obtain ⟨hxe, _⟩ := TmRed.sound hSig hr hx
        have hteq := (TmEq.truncRec_cong hA hC (.refl hC) (.refl hf) (.refl hsq) hxe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .truncRec_inTrunc =>
        obtain ⟨A, hA, hC, hf, hsq, hx, hEq⟩ := ht.inv_truncRec hSig
        obtain ⟨A0, _, ha0, hTruncEq⟩ := hx.inv_inTrunc hSig
        have ha : HasType S [] _ _ A := .conv ha0 hTruncEq.trunc_inj
        have hteq := (TmEq.truncRec_inTrunc hA hC hf hsq ha).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .truncRec_squash =>
        obtain ⟨A, hA, hC, hf, hsq, hx, hEq⟩ := ht.inv_truncRec hSig
        obtain ⟨A0, _, hx0, hy0, hTruncEq⟩ := hx.inv_squash hSig
        have hx0' : HasType S [] _ _ (.trunc A) := .conv hx0 hTruncEq
        have hy0' : HasType S [] _ _ (.trunc A) := .conv hy0 hTruncEq
        have hteq := (TmEq.truncRec_squash _ hA hC hf hsq hx0' hy0').conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .truncRec_fhcom (A0 := A0) =>
        obtain ⟨A, hA, hC, hf, hsq, hx, hEq⟩ := ht.inv_truncRec hSig
        obtain ⟨_, hTruncA0, ht1, ha1, hbd1, hTruncEq⟩ := hx.inv_fhcom hSig
        have hA0 := hTruncA0.inv_trunc
        have hA0A := hTruncEq.trunc_inj
        have hC0 := hC.ctxConv1 (.trunc hA0) hTruncEq
        have hf' := hf.ctxConv1 hA0 hA0A
        have hsq' : HasType S [] _ _ (truncSqTy A0 _) :=
          .conv hsq (truncSqTy_tyEq hA0 hA0A hC0 (.refl hC0)).sym
        have hteq := (TmEq.truncRec_fhcom hA0 hC0 hf' hsq' ht1 ha1 hbd1).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeTrunc_refl =>
        obtain ⟨hA, hb, hEq⟩ := ht.inv_coeTrunc hSig
        have hteq := (TmEq.coeTrunc_refl (.refl _) hA hb).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeTrunc_step hr =>
        obtain ⟨hA, hb, hEq⟩ := ht.inv_coeTrunc hSig
        obtain ⟨hbe, _⟩ := TmRed.sound hSig hr hb
        have hteq := (TmEq.coeTrunc_cong (.refl hA) (.refl _) (.refl _) hbe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeTrunc_inTrunc =>
        obtain ⟨hA, hb, hEq⟩ := ht.inv_coeTrunc hSig
        obtain ⟨A0, _, ha0, hTruncEq⟩ := hb.inv_inTrunc hSig
        have ha := HasType.conv ha0 hTruncEq.trunc_inj
        have hteq := (TmEq.coeTrunc_inTrunc hA ha).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeTrunc_squash (s := s0) =>
        obtain ⟨hA, hb, hEq⟩ := ht.inv_coeTrunc hSig
        obtain ⟨A0, _, hx0, hy0, hTruncEq⟩ := hb.inv_squash hSig
        have hx := HasType.conv hx0 hTruncEq
        have hy := HasType.conv hy0 hTruncEq
        have hteq := (TmEq.coeTrunc_squash (s := s0) hA hx hy).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeTrunc_fhcom (A := A1) (A0 := A0) (r := r0) (r' := r'0) (s := s0) (s' := s'0) (ψ := ψ0) (v := v0) (c := c0) =>
        obtain ⟨hA, hb, hEq⟩ := ht.inv_coeTrunc hSig
        obtain ⟨_, _, hv, hc, hbd, hTruncEq⟩ := hb.inv_fhcom hSig
        have hfhEq : TmEq S [] _ (.fhcom (.trunc A0) s0 s'0 ψ0 v0 c0)
            (.fhcom (.trunc (A1.dsubst1 r0)) s0 s'0 ψ0 v0 c0) (.trunc (A1.dsubst1 r0)) :=
          .conv (.fhcom_cong rfl rfl hTruncEq (.refl s0) (.refl s'0) ⟨.head [] _, .head [] _⟩
            (.refl hv) (.refl hc) hbd) hTruncEq
        have hstep1 := TmEq.coeTrunc_cong (.refl hA) (.refl r0) (.refl r'0) hfhEq
        have hv' : HasType S [ψ0.dshift] _ v0 (Ty.trunc (A1.dsubst1 r0)).dshift :=
          .conv hv (hTruncEq.dshift.faceCons _)
        have hc' : HasType S [] _ c0 (.trunc (A1.dsubst1 r0)) := .conv hc hTruncEq
        have hbd' : TmEq S [ψ0] _ (v0.dsubst1 s0) c0 (.trunc (A1.dsubst1 r0)) := .conv hbd (hTruncEq.faceCons _)
        have hstep2 := TmEq.coeTrunc_fhcom (r' := r'0) (s' := s'0) hA hv' hc' hbd'
        have hteq := (hstep1.trans hstep2).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .idRec_step hr =>
        obtain ⟨a1, hA, ha0, hC, hd, he, hEq⟩ := ht.inv_idRec hSig
        obtain ⟨hee, _⟩ := TmRed.sound hSig hr he
        have hteq := (TmEq.idRec_cong hA (.refl hA) ha0 (.refl ha0) hC (.refl hC) (.refl hd) hee).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .idRec_idIn (A := A) (a0 := a0) =>
        obtain ⟨a1, hA, ha0, hC, hd, he, hEq⟩ := ht.inv_idRec hSig
        obtain ⟨A', a0', a1', hA', ha0', ha1', hp', hconst', hIdEq⟩ := he.inv_idIn hSig
        have hAA' : TyEq S [] _ A' A := hIdEq.id_inj_ty
        have ha0Eq : TmEq S [] _ a0' a0 A' := .id_inj_left hIdEq
        have ha1Eq : TmEq S [] _ a1' a1 A' := .id_inj_right hIdEq
        have ha1 : HasType S [] _ a1 A := (ha1Eq.hasTypes hSig).2.conv hAA'
        have hPathEq : TyEq S [] _ (.pathP A'.dshift a0' a1') (.pathP A.dshift a0 a1) :=
          .pathP hAA'.dshift (by rw [Ty.dsubst1_dshift]; exact ha0Eq) (by rw [Ty.dsubst1_dshift]; exact ha1Eq)
        have hp : HasType S [] _ _ (.pathP A.dshift a0 a1) := .conv hp' hPathEq
        have hconst : TmEq S _ _ (.papp _ (.var 0)) a0.dshift A.dshift :=
          (hconst'.trans (ha0Eq.dshift.faceCons _)).conv (hAA'.dshift.faceCons _)
        have hteq := (TmEq.idRec_idIn hA ha0 ha1 hC hd hp hconst).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .idRec_fhcom (A := A) (A0 := A0) (a0 := a0) (a0' := a0') (a1' := a1') (C := C) (dTerm := dTerm)
        (r := r0) (r' := r'0) (φ := φ0) (t := t0) (a := a_0) =>
        obtain ⟨a1, hA, ha0, hC, hd, he, hEq⟩ := ht.inv_idRec hSig
        obtain ⟨_, hId0, ht1, ha_1, hbd1, hIdEq⟩ := he.inv_fhcom hSig
        obtain ⟨hA0, ha0', ha1'⟩ := hId0.inv_id
        have hAA0 : TyEq S [] _ A0 A := hIdEq.id_inj_ty
        have ha0Eq : TmEq S [] _ a0' a0 A0 := .id_inj_left hIdEq
        have ha1Eq : TmEq S [] _ a1' a1 A0 := .id_inj_right hIdEq
        have ha1'A : HasType S [] _ a1' A := .conv ha1' hAA0
        have ha1EqA : TmEq S [] _ a1' a1 A := .conv ha1Eq hAA0
        have hId0ToA : TyEq S [] _ (.id A0 a0' a1') (.id A a0 a1') :=
          .id hAA0 ha0Eq (.refl ha1')
        have hIdATo1 : TyEq S [] _ (.id A a0 a1') (.id A a0 a1) :=
          .id (.refl hA) (.refl ha0) ha1EqA
        have hfhEq1 : TmEq S [] _ (.fhcom (.id A0 a0' a1') r0 r'0 φ0 t0 a_0)
            (.fhcom (.id A a0 a1') r0 r'0 φ0 t0 a_0) (.id A a0 a1') :=
          .conv (.fhcom_cong rfl rfl hId0ToA (.refl r0) (.refl r'0) ⟨.head [] _, .head [] _⟩
            (.refl ht1) (.refl ha_1) hbd1) hId0ToA
        have hfhEq2 : TmEq S [] _ (.fhcom (.id A a0 a1') r0 r'0 φ0 t0 a_0)
            (.fhcom (.id A0 a0' a1') r0 r'0 φ0 t0 a_0) (.id A a0 a1) :=
          (TmEq.conv hfhEq1 hIdATo1).sym
        have hstep1 := TmEq.idRec_cong hA (.refl hA) ha0 (.refl ha0) hC (.refl hC) (.refl hd)
          (.conv hfhEq1 hIdATo1)
        have ht1' : HasType S [φ0.dshift] _ t0 (.id A.dshift a0.dshift a1'.dshift) :=
          .conv ht1 (hId0ToA.dshift.faceCons _)
        have ha_1' : HasType S [] _ a_0 (.id A a0 a1') := .conv ha_1 hId0ToA
        have hbd1' : TmEq S [φ0] _ (t0.dsubst1 r0) a_0 (.id A a0 a1') :=
          .conv hbd1 (hId0ToA.faceCons _)
        have hstep2 : TmEq S [] _ (.idRec A a0 C dTerm (.fhcom (.id A a0 a1') r0 r'0 φ0 t0 a_0))
            (idRecFhcomReduct A a0 a1' C dTerm r0 r'0 φ0 t0 a_0)
            (C.tsubst2 a1' (.fhcom (.id A a0 a1') r0 r'0 φ0 t0 a_0)) :=
          TmEq.idRec_fhcom hA ha0 ha1'A hC hd ht1' ha_1' hbd1'
        have hCTyEq : TyEq S [] _
            (C.tsubst2 a1' (.fhcom (.id A a0 a1') r0 r'0 φ0 t0 a_0))
            (C.tsubst2 a1 (.fhcom (.id A0 a0' a1') r0 r'0 φ0 t0 a_0)) :=
          TyEq.tsubst2_cong ht.ctxWf hC ha1'A
            (by rw [ty_id_motive_tsubst1]; exact .fhcom rfl (.id hA ha0 ha1'A) ht1' ha_1' hbd1')
            ha1EqA (by rw [ty_id_motive_tsubst1]; exact .conv hfhEq2 hIdATo1.sym)
        have hteq := (hstep1.trans (hstep2.conv hCTyEq)).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeId_refl =>
        obtain ⟨hA, ha0, ha1, hb, hEq⟩ := ht.inv_coeId hSig
        have hteq := (TmEq.coeId_refl (.refl _) hA ha0 ha1 hb).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeId_step hr =>
        obtain ⟨hA, ha0, ha1, hb, hEq⟩ := ht.inv_coeId hSig
        obtain ⟨hbe, _⟩ := TmRed.sound hSig hr hb
        have hteq := (TmEq.coeId_cong (.refl hA) (.refl ha0) (.refl ha1) (.refl _) (.refl _) hbe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeId_idIn =>
        obtain ⟨hA, ha0, ha1, hb, hEq⟩ := ht.inv_coeId hSig
        obtain ⟨A', a0', a1', _, _, _, hp', hconst', hIdEq⟩ := hb.inv_idIn hSig
        have hAA' : TyEq S [] _ A' _ := hIdEq.id_inj_ty
        have ha0Eq : TmEq S [] _ a0' _ A' := .id_inj_left hIdEq
        have ha1Eq : TmEq S [] _ a1' _ A' := .id_inj_right hIdEq
        have hPathEq : TyEq S [] _ (.pathP A'.dshift a0' a1') (.pathP _ _ _) :=
          .pathP hAA'.dshift (by rw [Ty.dsubst1_dshift]; exact ha0Eq) (by rw [Ty.dsubst1_dshift]; exact ha1Eq)
        have hp : HasType S [] _ _ (.pathP _ _ _) := .conv hp' hPathEq
        have hconst : TmEq S _ _ (.papp _ (.var 0)) _ _ :=
          (hconst'.trans (ha0Eq.dshift.faceCons _)).conv (hAA'.dshift.faceCons _)
        have hteq := (TmEq.coeId_idIn hA ha0 ha1 hp hconst).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeId_fhcom (A := A1) (a0 := a0_1) (a1 := a1_1) (A0 := A0) (a0' := a0') (a1' := a1')
        (r := r0) (r' := r'0) (s := s0) (s' := s'0) (ψ := ψ0) (v := v0) (c := c0) =>
        obtain ⟨hA, ha0, ha1, hb, hEq⟩ := ht.inv_coeId hSig
        obtain ⟨_, _, hv, hc, hbd, hIdEq⟩ := hb.inv_fhcom hSig
        have hfhEq : TmEq S [] _ (.fhcom (.id A0 a0' a1') s0 s'0 ψ0 v0 c0)
            (.fhcom (.id (A1.dsubst1 r0) (a0_1.dsubst1 r0) (a1_1.dsubst1 r0)) s0 s'0 ψ0 v0 c0)
            (.id (A1.dsubst1 r0) (a0_1.dsubst1 r0) (a1_1.dsubst1 r0)) :=
          .conv (.fhcom_cong rfl rfl hIdEq (.refl s0) (.refl s'0) ⟨.head [] _, .head [] _⟩
            (.refl hv) (.refl hc) hbd) hIdEq
        have hstep1 := TmEq.coeId_cong (.refl hA) (.refl ha0) (.refl ha1) (.refl r0) (.refl r'0) hfhEq
        have hv' : HasType S [ψ0.dshift] _ v0 (.id (A1.dsubst1 r0).dshift (a0_1.dsubst1 r0).dshift (a1_1.dsubst1 r0).dshift) :=
          .conv hv (hIdEq.dshift.faceCons _)
        have hc' : HasType S [] _ c0 (.id (A1.dsubst1 r0) (a0_1.dsubst1 r0) (a1_1.dsubst1 r0)) := .conv hc hIdEq
        have hbd' : TmEq S [ψ0] _ (v0.dsubst1 s0) c0 (.id (A1.dsubst1 r0) (a0_1.dsubst1 r0) (a1_1.dsubst1 r0)) :=
          .conv hbd (hIdEq.faceCons _)
        have hstep2 := TmEq.coeId_fhcom (r' := r'0) (s' := s'0) hA ha0 ha1 hv' hc' hbd'
        have hteq := (hstep1.trans hstep2).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .quotEq_zero =>
        obtain ⟨A, R, hA, hR, ha0, ha1, hrel, hEq⟩ := ht.inv_quotEq hSig
        have hteq := (TmEq.quotEq_zero hA hR ha0 ha1 hrel).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .quotEq_one =>
        obtain ⟨A, R, hA, hR, ha0, ha1, hrel, hEq⟩ := ht.inv_quotEq hSig
        have hteq := (TmEq.quotEq_one hA hR ha0 ha1 hrel).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .quotTrunc_r0 (s := s0) =>
        obtain ⟨A, R, _, _, hx, hy, hp, hq, hEq⟩ := ht.inv_quotTrunc hSig
        have hteq := (TmEq.quotTrunc_r0 s0 hx hy hp hq).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .quotTrunc_r1 (s := s0) =>
        obtain ⟨A, R, _, _, hx, hy, hp, hq, hEq⟩ := ht.inv_quotTrunc hSig
        have hteq := (TmEq.quotTrunc_r1 s0 hx hy hp hq).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .quotTrunc_s0 (r := r0) =>
        obtain ⟨A, R, _, _, hx, hy, hp, hq, hEq⟩ := ht.inv_quotTrunc hSig
        have hteq := (TmEq.quotTrunc_s0 r0 hx hy hp hq).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .quotTrunc_s1 (r := r0) =>
        obtain ⟨A, R, _, _, hx, hy, hp, hq, hEq⟩ := ht.inv_quotTrunc hSig
        have hteq := (TmEq.quotTrunc_s1 r0 hx hy hp hq).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .quotRec_step hr =>
        obtain ⟨A, R, hA, hR, hC, hf, heq, htr, hx, hEq⟩ := ht.inv_quotRec hSig
        obtain ⟨hxe, _⟩ := TmRed.sound hSig hr hx
        have hteq := (TmEq.quotRec_cong hA hR hC (.refl hC) (.refl hf) (.refl heq) (.refl htr) hxe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .quotRec_quotIn =>
        obtain ⟨A, R, hA, hR, hC, hf, heq, htr, hx, hEq⟩ := ht.inv_quotRec hSig
        obtain ⟨A0, R0, _, _, ha0, hQEq⟩ := hx.inv_quotIn hSig
        have ha : HasType S [] _ _ A := .conv ha0 (TyEq.quot_inj_A hQEq)
        have hteq := (TmEq.quotRec_quotIn hA hR hC hf heq htr ha).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .quotRec_quotEq (r := r0) =>
        obtain ⟨A, R, hA, hR, hC, hf, heq, htr, hx, hEq⟩ := ht.inv_quotRec hSig
        obtain ⟨A0, R0, _, _, ha0, ha1, hrel, hQEq⟩ := hx.inv_quotEq hSig
        have hA0A := TyEq.quot_inj_A hQEq
        have ha0' : HasType S [] _ _ A := .conv ha0 hA0A
        have ha1' : HasType S [] _ _ A := .conv ha1 hA0A
        have hrel' : HasType S [] _ _ (R.tsubst2 _ _) := .conv hrel (TyEq.quot_inj_R hQEq ha0 ha1)
        have hteq := (TmEq.quotRec_quotEq r0 hA hR hC hf heq htr ha0' ha1' hrel').conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .quotRec_quotTrunc (r := r0) (s := s0) =>
        obtain ⟨A, R, hA, hR, hC, hf, heq, htr, hx, hEq⟩ := ht.inv_quotRec hSig
        obtain ⟨A0, R0, _, _, hx0, hy0, hp0, hq0, hQEq⟩ := hx.inv_quotTrunc hSig
        have hx0' : HasType S [] _ _ (.quot A R) := .conv hx0 hQEq
        have hy0' : HasType S [] _ _ (.quot A R) := .conv hy0 hQEq
        have hPathEq : TyEq S [] _ (.pathP (Ty.quot A0 R0).dshift _ _) (.pathP (Ty.quot A R).dshift _ _) :=
          .pathP hQEq.dshift (by rw [Ty.dsubst1_dshift]; exact .refl hx0) (by rw [Ty.dsubst1_dshift]; exact .refl hy0)
        have hp0' : HasType S [] _ _ (.pathP (Ty.quot A R).dshift _ _) := .conv hp0 hPathEq
        have hq0' : HasType S [] _ _ (.pathP (Ty.quot A R).dshift _ _) := .conv hq0 hPathEq
        have hteq := (TmEq.quotRec_quotTrunc r0 s0 hA hR hC hf heq htr hx0' hy0' hp0' hq0').conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .quotRec_fhcom (A0 := A0) (R0 := R0) (C := C) (f := f) (eq := eq) (tr := tr)
        (r := r0) (r' := r'0) (φ := φ0) (t := t0) (a := a0) =>
        obtain ⟨A, R, hA, hR, hC, hf, heq, htr, hx, hEq⟩ := ht.inv_quotRec hSig
        obtain ⟨_, _, ht1, ha1, hbd1, hQEq⟩ := hx.inv_fhcom hSig
        have hfhEq : TmEq S [] Γ (.fhcom (.quot A0 R0) r0 r'0 φ0 t0 a0)
            (.fhcom (.quot A R) r0 r'0 φ0 t0 a0) (.quot A R) :=
          .conv (.fhcom_cong rfl rfl hQEq (.refl r0) (.refl r'0) ⟨.head [] _, .head [] _⟩
            (.refl ht1) (.refl ha1) hbd1) hQEq
        have hstep1 := TmEq.quotRec_cong hA hR hC (.refl hC) (.refl hf) (.refl heq) (.refl htr) hfhEq
        have ht1' : HasType S [φ0.dshift] Γ.dshift t0 (Ty.quot A R).dshift := .conv ht1 (hQEq.dshift.faceCons _)
        have ha1' : HasType S [] Γ a0 (.quot A R) := .conv ha1 hQEq
        have hbd1' : TmEq S [φ0] Γ (t0.dsubst1 r0) a0 (.quot A R) := .conv hbd1 (hQEq.faceCons _)
        have hstep2 := TmEq.quotRec_fhcom (r' := r'0) hA hR hC hf heq htr ht1' ha1' hbd1'
        obtain ⟨_, hComT, hComB, hComCap, _⟩ := (hstep2.hasTypes hSig).2.inv_com hSig
        have ht_wk1 : HasType S [φ0.dshift.dshift] Γ.dshift.dshift
            (t0.dsubst DSub.wk1) (Ty.quot A R).dshift.dshift := by
          have h := ht1'.dsubst DSub.wk1
          change HasType S (FaceCtx.dsubst DSub.wk1 (φ0.dshift :: FaceCtx.dshift []))
            (Ctx.dsubst DSub.wk1 Γ.dshift) (t0.dsubst DSub.wk1) (Ty.dsubst DSub.wk1 (Ty.quot A R).dshift) at h
          rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift, ty_wk1_dshift] at h
          exact h
        have hcap_wk1 : TmEq S [φ0.dshift] Γ.dshift
            ((t0.dsubst DSub.wk1).dsubst1 r0.dshift) a0.dshift (Ty.quot A R).dshift := by
          rw [tm_single_dshift_wk1]; exact hbd1'.dshift
        have hFillEq : TmEq S [] Γ.dshift (fhcomFill (.quot A R) r0 φ0 t0 a0)
            (fhcomFill (.quot A0 R0) r0 φ0 t0 a0) (Ty.quot A R).dshift :=
          .fhcom_cong rfl rfl hQEq.dshift.sym (.refl _) (.refl _) ⟨.head [] _, .head [] _⟩
            (.refl ht_wk1) (.refl ha1'.dshift) hcap_wk1
        have hComTyEq : TyEq S [] Γ.dshift
            (C.dshift.tsubst1 (fhcomFill (.quot A R) r0 φ0 t0 a0))
            (C.dshift.tsubst1 (fhcomFill (.quot A0 R0) r0 φ0 t0 a0)) :=
          TyEq.tsubst1_cong ht.ctxWf.dshift hC.dshift (hFillEq.hasTypes hSig).1 hFillEq
        have hstep3 : TmEq S [] Γ
            (quotRecFhcomReduct A R C f eq tr r0 r'0 φ0 t0 a0)
            (quotRecFhcomReduct A0 R0 C f eq tr r0 r'0 φ0 t0 a0)
            ((C.dshift.tsubst1 (fhcomFill (.quot A R) r0 φ0 t0 a0)).dsubst1 r'0) :=
          TmEq.com_cong hComTyEq (.refl r0) (.refl r'0) ⟨.head [] _, .head [] _⟩
            (.refl hComT) (.refl hComB) hComCap
        have hRedTy : ((C.dshift.tsubst1 (fhcomFill (.quot A R) r0 φ0 t0 a0)).dsubst1 r'0) =
            C.tsubst1 (.fhcom (.quot A R) r0 r'0 φ0 t0 a0) := by
          simp only [ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
        rw [hRedTy] at hstep3
        have hCTyEq : TyEq S [] Γ
            (C.tsubst1 (.fhcom (.quot A R) r0 r'0 φ0 t0 a0))
            (C.tsubst1 (.fhcom (.quot A0 R0) r0 r'0 φ0 t0 a0)) :=
          TyEq.tsubst1_cong ht.ctxWf hC (hfhEq.hasTypes hSig).2 hfhEq.sym
        have hteq := ((hstep1.trans ((hstep2.trans hstep3).conv hCTyEq))).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeQuot_refl =>
        obtain ⟨hA, hR, hb, hEq⟩ := ht.inv_coeQuot hSig
        have hteq := (TmEq.coeQuot_refl (.refl _) hA hR hb).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeQuot_step hr =>
        obtain ⟨hA, hR, hb, hEq⟩ := ht.inv_coeQuot hSig
        obtain ⟨hbe, _⟩ := TmRed.sound hSig hr hb
        have hteq := (TmEq.coeQuot_cong hA (.refl hA) (.refl hR) (.refl _) (.refl _) hbe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeQuot_quotIn =>
        obtain ⟨hA, hR, hb, hEq⟩ := ht.inv_coeQuot hSig
        obtain ⟨A0, R0, _, _, ha0, hQEq⟩ := hb.inv_quotIn hSig
        have ha := HasType.conv ha0 (TyEq.quot_inj_A hQEq)
        have hteq := (TmEq.coeQuot_quotIn hA hR ha).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeQuot_quotEq (s := s0) =>
        obtain ⟨hA, hR, hb, hEq⟩ := ht.inv_coeQuot hSig
        obtain ⟨A0, R0, _, _, ha0, ha1, hrel, hQEq⟩ := hb.inv_quotEq hSig
        have hA0A := TyEq.quot_inj_A hQEq
        have ha0' := HasType.conv ha0 hA0A
        have ha1' := HasType.conv ha1 hA0A
        have hrel' := HasType.conv hrel (TyEq.quot_inj_R hQEq ha0 ha1)
        have hteq := (TmEq.coeQuot_quotEq (s := s0) hA hR ha0' ha1' hrel').conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeQuot_quotTrunc (r := r0) (s := s0) =>
        obtain ⟨hA, hR, hb, hEq⟩ := ht.inv_coeQuot hSig
        obtain ⟨A0, R0, _, _, hx0, hy0, hp0, hq0, hQEq⟩ := hb.inv_quotTrunc hSig
        have hx0' := HasType.conv hx0 hQEq
        have hy0' := HasType.conv hy0 hQEq
        have hPathEq : TyEq S [] _ (.pathP (Ty.quot A0 R0).dshift _ _) (.pathP (Ty.quot _ _).dshift _ _) :=
          .pathP hQEq.dshift (by rw [Ty.dsubst1_dshift]; exact .refl hx0) (by rw [Ty.dsubst1_dshift]; exact .refl hy0)
        have hp0' := HasType.conv hp0 hPathEq
        have hq0' := HasType.conv hq0 hPathEq
        have hteq := (TmEq.coeQuot_quotTrunc (r := r0) (s := s0) hA hR hx0' hy0' hp0' hq0').conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coeQuot_fhcom (A := A1) (R := R1) (A0 := A0) (R0 := R0)
        (r := r0) (r' := r'0) (s := s0) (s' := s'0) (ψ := ψ0) (v := v0) (c := c0) =>
        obtain ⟨hA, hR, hb, hEq⟩ := ht.inv_coeQuot hSig
        obtain ⟨_, _, hv, hc, hbd, hQEq⟩ := hb.inv_fhcom hSig
        have hfhEq : TmEq S [] _ (.fhcom (.quot A0 R0) s0 s'0 ψ0 v0 c0)
            (.fhcom (.quot (A1.dsubst1 r0) (R1.dsubst1 r0)) s0 s'0 ψ0 v0 c0)
            (.quot (A1.dsubst1 r0) (R1.dsubst1 r0)) :=
          .conv (.fhcom_cong rfl rfl hQEq (.refl s0) (.refl s'0) ⟨.head [] _, .head [] _⟩
            (.refl hv) (.refl hc) hbd) hQEq
        have hstep1 := TmEq.coeQuot_cong hA (.refl hA) (.refl hR) (.refl r0) (.refl r'0) hfhEq
        have hv' : HasType S [ψ0.dshift] _ v0 (Ty.quot (A1.dsubst1 r0) (R1.dsubst1 r0)).dshift :=
          .conv hv (hQEq.dshift.faceCons _)
        have hc' : HasType S [] _ c0 (.quot (A1.dsubst1 r0) (R1.dsubst1 r0)) := .conv hc hQEq
        have hbd' : TmEq S [ψ0] _ (v0.dsubst1 s0) c0 (.quot (A1.dsubst1 r0) (R1.dsubst1 r0)) :=
          .conv hbd (hQEq.faceCons _)
        have hstep2 := TmEq.coeQuot_fhcom (r' := r'0) (s' := s'0) hA hR hv' hc' hbd'
        have hteq := (hstep1.trans hstep2).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .glueP_zero =>
        obtain ⟨A, B, C, hA, hB, hC, hf, hg, hc, hEq⟩ := ht.inv_glueP hSig
        have hteq := (TmEq.glueP_zero hA hB hC hf hg hc).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .glueP_one =>
        obtain ⟨A, B, C, hA, hB, hC, hf, hg, hc, hEq⟩ := ht.inv_glueP hSig
        have hteq := (TmEq.glueP_one hA hB hC hf hg hc).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .pushoutRec_step hr =>
        obtain ⟨A, B, C, f, g, hA, hB, hC, hf, hg, hM, hfl, hfr, hfg, hfg0, hfg1, hx, hEq⟩ := ht.inv_pushoutRec hSig
        obtain ⟨hxe, _⟩ := TmRed.sound hSig hr hx
        have hteq := (TmEq.pushoutRec_cong hA hB hC hf hg hM (.refl hM) (.refl hfl) (.refl hfr) (.refl hfg) hfg0 hfg1 hxe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .pushoutRec_inlP =>
        obtain ⟨A, B, C, f, g, hA, hB, hC, hf, hg, hM, hfl, hfr, hfg, hfg0, hfg1, hx, hEq⟩ := ht.inv_pushoutRec hSig
        obtain ⟨A0, B0, C0, f0, g0, _, _, _, _, _, ha0, hPEq⟩ := hx.inv_inlP hSig
        have ha : HasType S [] _ _ A := .conv ha0 (TyEq.pushout_inj_A hPEq)
        have hteq := (TmEq.pushoutRec_inlP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ha).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .pushoutRec_inrP =>
        obtain ⟨A, B, C, f, g, hA, hB, hC, hf, hg, hM, hfl, hfr, hfg, hfg0, hfg1, hx, hEq⟩ := ht.inv_pushoutRec hSig
        obtain ⟨A0, B0, C0, f0, g0, _, _, _, _, _, hb0, hPEq⟩ := hx.inv_inrP hSig
        have hb : HasType S [] _ _ B := .conv hb0 (TyEq.pushout_inj_B hPEq)
        have hteq := (TmEq.pushoutRec_inrP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hb).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .pushoutRec_glueP (M := M) (f := f0) (g := g0) (c := c0) (r := r0) =>
        obtain ⟨A, B, C, f, g, hA, hB, hC, hf, hg, hM, hfl, hfr, hfg, hfg0, hfg1, hx, hEq⟩ := ht.inv_pushoutRec hSig
        obtain ⟨A0, B0, C0, _, _, _, _, _, hc0, hPEq⟩ := hx.inv_glueP hSig
        have hA0A := TyEq.pushout_inj_A hPEq
        have hB0B := TyEq.pushout_inj_B hPEq
        have hC0C := TyEq.pushout_inj_C hPEq
        have hPiCA : TyEq S [] Γ (.pi C0 A0.tshift) (.pi C A.tshift) :=
          .pi (hC0C.tyWfs hSig).1 hC0C (hA0A.tshift ht.ctxWf (hC0C.tyWfs hSig).1)
        have hPiCB : TyEq S [] Γ (.pi C0 B0.tshift) (.pi C B.tshift) :=
          .pi (hC0C.tyWfs hSig).1 hC0C (hB0B.tshift ht.ctxWf (hC0C.tyWfs hSig).1)
        have hff : TmEq S [] Γ f0 f (.pi C A.tshift) := .conv (TmEq.pushout_inj_f hPEq) hPiCA
        have hgg : TmEq S [] Γ g0 g (.pi C B.tshift) := .conv (TmEq.pushout_inj_g hPEq) hPiCB
        have hc : HasType S [] Γ c0 C := .conv hc0 hC0C
        have hGlueEq : TmEq S [] Γ (.glueP f0 g0 c0 r0) (.glueP f g c0 r0) (.pushout A B C f g) :=
          .conv (.glueP_cong hA hB hC hff hgg (.refl hc) (.refl r0))
            (.pushout (.refl hA) (.refl hB) (.refl hC) hff hgg)
        have hstep1 := TmEq.pushoutRec_cong hA hB hC hf hg hM (.refl hM) (.refl hfl) (.refl hfr) (.refl hfg) hfg0 hfg1 hGlueEq
        have hMGlue : TyEq S [] Γ (M.tsubst1 (.glueP f g c0 r0)) (M.tsubst1 (.glueP f0 g0 c0 r0)) :=
          TyEq.tsubst1_cong ht.ctxWf hM (hGlueEq.hasTypes hSig).2 hGlueEq.sym
        have hstep2 := (TmEq.pushoutRec_glueP r0 hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hc).conv hMGlue
        have hteq := (hstep1.trans hstep2).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .pushoutRec_fhcom (A0 := A0) (B0 := B0) (C0 := C0) (f0 := f0) (g0 := g0)
        (M := M) (fl := fl) (fr := fr) (fg := fg) (r := r0) (r' := r'0) (φ := φ0) (t := t0) (a := a0) =>
        obtain ⟨A, B, C, f, g, hA, hB, hC, hf, hg, hM, hfl, hfr, hfg, hfg0, hfg1, hx, hEq⟩ := ht.inv_pushoutRec hSig
        obtain ⟨_, _, ht1, ha1, hbd1, hPEq⟩ := hx.inv_fhcom hSig
        have hfhEq : TmEq S [] Γ (.fhcom (.pushout A0 B0 C0 f0 g0) r0 r'0 φ0 t0 a0)
            (.fhcom (.pushout A B C f g) r0 r'0 φ0 t0 a0) (.pushout A B C f g) :=
          .conv (.fhcom_cong rfl rfl hPEq (.refl r0) (.refl r'0) ⟨.head [] _, .head [] _⟩
            (.refl ht1) (.refl ha1) hbd1) hPEq
        have hstep1 := TmEq.pushoutRec_cong hA hB hC hf hg hM (.refl hM) (.refl hfl) (.refl hfr) (.refl hfg) hfg0 hfg1 hfhEq
        have ht1' : HasType S [φ0.dshift] Γ.dshift t0 (Ty.pushout A B C f g).dshift := .conv ht1 (hPEq.dshift.faceCons _)
        have ha1' : HasType S [] Γ a0 (.pushout A B C f g) := .conv ha1 hPEq
        have hbd1' : TmEq S [φ0] Γ (t0.dsubst1 r0) a0 (.pushout A B C f g) := .conv hbd1 (hPEq.faceCons _)
        have hstep2 := TmEq.pushoutRec_fhcom (r' := r'0) hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ht1' ha1' hbd1'
        obtain ⟨_, hComT, hComB, hComCap, _⟩ := (hstep2.hasTypes hSig).2.inv_com hSig
        have ht_wk1 : HasType S [φ0.dshift.dshift] Γ.dshift.dshift
            (t0.dsubst DSub.wk1) (Ty.pushout A B C f g).dshift.dshift := by
          have h := ht1'.dsubst DSub.wk1
          change HasType S (FaceCtx.dsubst DSub.wk1 (φ0.dshift :: FaceCtx.dshift []))
            (Ctx.dsubst DSub.wk1 Γ.dshift) (t0.dsubst DSub.wk1) (Ty.dsubst DSub.wk1 (Ty.pushout A B C f g).dshift) at h
          rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift, ty_wk1_dshift] at h
          exact h
        have hcap_wk1 : TmEq S [φ0.dshift] Γ.dshift
            ((t0.dsubst DSub.wk1).dsubst1 r0.dshift) a0.dshift (Ty.pushout A B C f g).dshift := by
          rw [tm_single_dshift_wk1]; exact hbd1'.dshift
        have hFillEq : TmEq S [] Γ.dshift (fhcomFill (.pushout A B C f g) r0 φ0 t0 a0)
            (fhcomFill (.pushout A0 B0 C0 f0 g0) r0 φ0 t0 a0) (Ty.pushout A B C f g).dshift :=
          .fhcom_cong rfl rfl hPEq.dshift.sym (.refl _) (.refl _) ⟨.head [] _, .head [] _⟩
            (.refl ht_wk1) (.refl ha1'.dshift) hcap_wk1
        have hComTyEq : TyEq S [] Γ.dshift
            (M.dshift.tsubst1 (fhcomFill (.pushout A B C f g) r0 φ0 t0 a0))
            (M.dshift.tsubst1 (fhcomFill (.pushout A0 B0 C0 f0 g0) r0 φ0 t0 a0)) :=
          TyEq.tsubst1_cong ht.ctxWf.dshift hM.dshift (hFillEq.hasTypes hSig).1 hFillEq
        have hstep3 : TmEq S [] Γ
            (pushoutRecFhcomReduct A B C f g M fl fr fg r0 r'0 φ0 t0 a0)
            (pushoutRecFhcomReduct A0 B0 C0 f0 g0 M fl fr fg r0 r'0 φ0 t0 a0)
            ((M.dshift.tsubst1 (fhcomFill (.pushout A B C f g) r0 φ0 t0 a0)).dsubst1 r'0) :=
          TmEq.com_cong hComTyEq (.refl r0) (.refl r'0) ⟨.head [] _, .head [] _⟩
            (.refl hComT) (.refl hComB) hComCap
        have hRedTy : ((M.dshift.tsubst1 (fhcomFill (.pushout A B C f g) r0 φ0 t0 a0)).dsubst1 r'0) =
            M.tsubst1 (.fhcom (.pushout A B C f g) r0 r'0 φ0 t0 a0) := by
          simp only [ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
        rw [hRedTy] at hstep3
        have hMTyEq : TyEq S [] Γ
            (M.tsubst1 (.fhcom (.pushout A B C f g) r0 r'0 φ0 t0 a0))
            (M.tsubst1 (.fhcom (.pushout A0 B0 C0 f0 g0) r0 r'0 φ0 t0 a0)) :=
          TyEq.tsubst1_cong ht.ctxWf hM (hfhEq.hasTypes hSig).2 hfhEq.sym
        have hteq := ((hstep1.trans ((hstep2.trans hstep3).conv hMTyEq))).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coePushout_refl =>
        obtain ⟨hA, hB, hC, hf, hg, hb, hEq⟩ := ht.inv_coePushout hSig
        have hteq := (TmEq.coePushout_refl (.refl _) hA hB hC hf hg hb).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coePushout_step hr =>
        obtain ⟨hA, hB, hC, hf, hg, hb, hEq⟩ := ht.inv_coePushout hSig
        obtain ⟨hbe, _⟩ := TmRed.sound hSig hr hb
        have hteq := (TmEq.coePushout_cong (.refl hA) (.refl hB) (.refl hC) (.refl hf) (.refl hg) (.refl _) (.refl _) hbe).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coePushout_inlP =>
        obtain ⟨hA, hB, hC, hf, hg, hb, hEq⟩ := ht.inv_coePushout hSig
        obtain ⟨A0, B0, C0, f0, g0, _, _, _, _, _, ha0, hPEq⟩ := hb.inv_inlP hSig
        have ha := HasType.conv ha0 (TyEq.pushout_inj_A hPEq)
        have hteq := (TmEq.coePushout_inlP hA hB hC hf hg ha).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coePushout_inrP =>
        obtain ⟨hA, hB, hC, hf, hg, hb, hEq⟩ := ht.inv_coePushout hSig
        obtain ⟨A0, B0, C0, f0, g0, _, _, _, _, _, hb0, hPEq⟩ := hb.inv_inrP hSig
        have hb' := HasType.conv hb0 (TyEq.pushout_inj_B hPEq)
        have hteq := (TmEq.coePushout_inrP hA hB hC hf hg hb').conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coePushout_glueP (A := A1) (B := B1) (C := C1) (f := f1) (g := g1)
        (f0 := f0) (g0 := g0) (c := c0) (r := r0) (r' := r'0) (s := s0) =>
        obtain ⟨hA, hB, hC, hf, hg, hb, hEq⟩ := ht.inv_coePushout hSig
        obtain ⟨A0, B0, C0, _, _, _, _, _, hc0, hPEq⟩ := hb.inv_glueP hSig
        have hA0A := TyEq.pushout_inj_A hPEq
        have hB0B := TyEq.pushout_inj_B hPEq
        have hC0C := TyEq.pushout_inj_C hPEq
        have hPiCA : TyEq S [] Γ (.pi C0 A0.tshift) (.pi (C1.dsubst1 r0) (A1.dsubst1 r0).tshift) :=
          .pi (hC0C.tyWfs hSig).1 hC0C (hA0A.tshift ht.ctxWf (hC0C.tyWfs hSig).1)
        have hPiCB : TyEq S [] Γ (.pi C0 B0.tshift) (.pi (C1.dsubst1 r0) (B1.dsubst1 r0).tshift) :=
          .pi (hC0C.tyWfs hSig).1 hC0C (hB0B.tshift ht.ctxWf (hC0C.tyWfs hSig).1)
        have hff : TmEq S [] Γ f0 (f1.dsubst1 r0) (.pi (C1.dsubst1 r0) (A1.dsubst1 r0).tshift) :=
          .conv (TmEq.pushout_inj_f hPEq) hPiCA
        have hgg : TmEq S [] Γ g0 (g1.dsubst1 r0) (.pi (C1.dsubst1 r0) (B1.dsubst1 r0).tshift) :=
          .conv (TmEq.pushout_inj_g hPEq) hPiCB
        have hc : HasType S [] Γ c0 (C1.dsubst1 r0) := .conv hc0 hC0C
        have hGlueEq : TmEq S [] Γ (.glueP f0 g0 c0 s0) (.glueP (f1.dsubst1 r0) (g1.dsubst1 r0) c0 s0)
            (.pushout (A1.dsubst1 r0) (B1.dsubst1 r0) (C1.dsubst1 r0) (f1.dsubst1 r0) (g1.dsubst1 r0)) :=
          .conv (.glueP_cong (hA.dsubst1 r0) (hB.dsubst1 r0) (hC.dsubst1 r0) hff hgg (.refl hc) (.refl s0))
            (.pushout (.refl (hA.dsubst1 r0)) (.refl (hB.dsubst1 r0)) (.refl (hC.dsubst1 r0)) hff hgg)
        have hstep1 := TmEq.coePushout_cong (.refl hA) (.refl hB) (.refl hC) (.refl hf) (.refl hg) (.refl r0) (.refl r'0) hGlueEq
        have hstep2 := TmEq.coePushout_glueP (r' := r'0) (s := s0) hA hB hC hf hg hc
        have hteq := (hstep1.trans hstep2).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .coePushout_fhcom (A := A1) (B := B1) (C := C1) (f := f1) (g := g1)
        (A0 := A0) (B0 := B0) (C0 := C0) (f0 := f0) (g0 := g0)
        (r := r0) (r' := r'0) (s := s0) (s' := s'0) (ψ := ψ0) (v := v0) (c := c0) =>
        obtain ⟨hA, hB, hC, hf, hg, hb, hEq⟩ := ht.inv_coePushout hSig
        obtain ⟨_, _, hv, hc, hbd, hPEq⟩ := hb.inv_fhcom hSig
        have hfhEq : TmEq S [] _ (.fhcom (.pushout A0 B0 C0 f0 g0) s0 s'0 ψ0 v0 c0)
            (.fhcom (.pushout (A1.dsubst1 r0) (B1.dsubst1 r0) (C1.dsubst1 r0) (f1.dsubst1 r0) (g1.dsubst1 r0)) s0 s'0 ψ0 v0 c0)
            (.pushout (A1.dsubst1 r0) (B1.dsubst1 r0) (C1.dsubst1 r0) (f1.dsubst1 r0) (g1.dsubst1 r0)) :=
          .conv (.fhcom_cong rfl rfl hPEq (.refl s0) (.refl s'0) ⟨.head [] _, .head [] _⟩
            (.refl hv) (.refl hc) hbd) hPEq
        have hstep1 := TmEq.coePushout_cong (.refl hA) (.refl hB) (.refl hC) (.refl hf) (.refl hg) (.refl r0) (.refl r'0) hfhEq
        have hv' : HasType S [ψ0.dshift] _ v0
            (Ty.pushout (A1.dsubst1 r0) (B1.dsubst1 r0) (C1.dsubst1 r0) (f1.dsubst1 r0) (g1.dsubst1 r0)).dshift :=
          .conv hv (hPEq.dshift.faceCons _)
        have hc' : HasType S [] _ c0
            (.pushout (A1.dsubst1 r0) (B1.dsubst1 r0) (C1.dsubst1 r0) (f1.dsubst1 r0) (g1.dsubst1 r0)) := .conv hc hPEq
        have hbd' : TmEq S [ψ0] _ (v0.dsubst1 s0) c0
            (.pushout (A1.dsubst1 r0) (B1.dsubst1 r0) (C1.dsubst1 r0) (f1.dsubst1 r0) (g1.dsubst1 r0)) :=
          .conv hbd (hPEq.faceCons _)
        have hstep2 := TmEq.coePushout_fhcom (r' := r'0) (s' := s'0) hA hB hC hf hg hv' hc' hbd'
        have hteq := (hstep1.trans hstep2).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .split_l hφ =>
        obtain ⟨_, hTwf, ht1, hu1, hov⟩ := ht.inv_split hSig
        have hteq := TmEq.split_l (extCofSatBool_id_sound hφ) hTwf ht1 hu1 hov
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .split_r hψ =>
        obtain ⟨_, hTwf, ht1, hu1, hov⟩ := ht.inv_split hSig
        have hteq := TmEq.split_r (extCofSatBool_id_sound hψ) hTwf ht1 hu1 hov
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_step hr =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨hae, _⟩ := TmRed.sound hSig hr ha
        have hteq := (TmEq.lift_cong hae).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cEmpty (l := l0) =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        have hU := ha.inv_cEmpty hSig
        have hteq := (TmEq.lift_cEmpty l0 ha.ctxWf).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cUnit (l := l0) =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        have hU := ha.inv_cUnit hSig
        have hteq := (TmEq.lift_cUnit l0 ha.ctxWf).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cBool (l := l0) =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        have hU := ha.inv_cBool hSig
        have hteq := (TmEq.lift_cBool l0 ha.ctxWf).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cNat (l := l0) =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        have hU := ha.inv_cNat hSig
        have hteq := (TmEq.lift_cNat l0 ha.ctxWf).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cU =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨hjl, hU⟩ := ha.inv_cU hSig
        have hteq := (TmEq.lift_cU hjl ha.ctxWf).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cSum =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨l1, l2, hx, hy, hU⟩ := ha.inv_cSum hSig
        have hteq := (TmEq.lift_cSum hx hy).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cPi =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨l1, l2, hx, hy, hU⟩ := ha.inv_cPi hSig
        have hteq := (TmEq.lift_cPi hx hy).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cSigma =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨l1, l2, hx, hy, hU⟩ := ha.inv_cSigma hSig
        have hteq := (TmEq.lift_cSigma hx hy).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cPathP =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨l', hx, h0, h1, hU⟩ := ha.inv_cPathP hSig
        have hteq := (TmEq.lift_cPathP hx h0 h1).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cGlue =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨l', ht1, hb1, he1, hU⟩ := ha.inv_cGlue hSig
        have hteq := (TmEq.lift_cGlue ht1 hb1 he1).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cList =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨l', hx, hU⟩ := ha.inv_cList hSig
        have hteq := (TmEq.lift_cList hx).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cS1 (l := l') =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        have hU := ha.inv_cS1 hSig
        have hteq := (TmEq.lift_cS1 l' ht.ctxWf).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cSusp =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨l', hx, hU⟩ := ha.inv_cSusp hSig
        have hteq := (TmEq.lift_cSusp hx).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cTrunc =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨l', hx, hU⟩ := ha.inv_cTrunc hSig
        have hteq := (TmEq.lift_cTrunc hx).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cId =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨l', hx, h0, h1, hU⟩ := ha.inv_cId hSig
        have hteq := (TmEq.lift_cId hx h0 h1).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cQuot =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨l1, l2, hx, hr, hU⟩ := ha.inv_cQuot hSig
        have hteq := (TmEq.lift_cQuot hx hr).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .lift_cPushout =>
        obtain ⟨l, ha, hEq⟩ := ht.inv_lift hSig
        obtain ⟨l1, l2, l3, hx, hy, hz, hf, hg, hU⟩ := ha.inv_cPushout hSig
        have hteq := (TmEq.lift_cPushout hx hy hz hf hg).conv ((TyEq.u_succ_cong hU).trans hEq)
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .cGlue_face hφ =>
        obtain ⟨l, ht1, hb1, he1, hEq⟩ := ht.inv_cGlue hSig
        have hteq := (TmEq.cGlue_face (extCofSatBool_id_sound hφ) ht1 hb1 he1).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .glueTm_face hφ =>
        obtain ⟨hT, hB, he, hu, ha, hbd, hEq⟩ := ht.inv_glueTm hSig
        have hteq := (TmEq.glueTm_face (extCofSatBool_id_sound hφ) hT hB he hu ha hbd).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .unglue_step hr =>
        obtain ⟨T0, hT0, hB, he, hg, hEq⟩ := ht.inv_unglue hSig
        obtain ⟨hge, _⟩ := TmRed.sound hSig hr hg
        have hteq := (TmEq.unglue_cong ⟨.head [] _, .head [] _⟩ hT0 (.refl hB) (.refl he) hge).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .unglue_face hφ =>
        obtain ⟨T0, hT0, hB, he, hg, hEq⟩ := ht.inv_unglue hSig
        have hteq := (TmEq.unglue_face (extCofSatBool_id_sound hφ) hT0 hB he hg).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .unglue_beta =>
        obtain ⟨T0, hT0, hB, he, hg, hEq⟩ := ht.inv_unglue hSig
        obtain ⟨hT1, hB1, he1, hu1, ha1, hbd1, _⟩ := hg.inv_glueTm hSig
        have hteq := (TmEq.unglue_beta hT1 hB1 he1 hu1 ha1 hbd1).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_ty_step hAred =>
        obtain ⟨hAwf, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        obtain ⟨hAA', _⟩ := TyRed.sound hSig hAred hAwf
        have hteq := (TmEq.com_cong hAA' (.refl _) (.refl _)
          ⟨.head [] _, .head [] _⟩ (.refl ht1) (.refl hb) hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_refl =>
        obtain ⟨hAwf, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        have hteq := (TmEq.com_refl (.refl _) hAwf ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_face hφ =>
        obtain ⟨hAwf, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        have hteq := (TmEq.com_face (extCofSatBool_id_sound hφ) hAwf ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_u (r' := r'0) =>
        obtain ⟨hAwf, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        have hteq := (TmEq.com_u (r' := r'0) ht.ctxWf ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_glue =>
        obtain ⟨hGlue, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        obtain ⟨hT, hB, he⟩ := hGlue.inv_glue
        have hteq := (TmEq.com_glue hT hB he ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_pi =>
        obtain ⟨hPi, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        obtain ⟨hA1, hB1⟩ := tyWf_inv_pi' hPi
        have hteq := (TmEq.com_pi hA1 hB1 ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_sigma =>
        obtain ⟨hSigTy, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        obtain ⟨hA1, hB1⟩ := tyWf_inv_sigma' hSigTy
        have hteq := (TmEq.com_sigma hA1 hB1 ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_s1 (r' := r'0) =>
        obtain ⟨_, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        have hteq := (TmEq.com_fhcom (A := .s1) (r' := r'0) rfl (.s1 ht.ctxWf) ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_susp =>
        obtain ⟨hSusp, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        have hA1 := hSusp.inv_susp
        have hteq := (TmEq.com_susp hA1 ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_trunc =>
        obtain ⟨hTrunc, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        have hA1 := hTrunc.inv_trunc
        have hteq := (TmEq.com_trunc hA1 ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_id =>
        obtain ⟨hId, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        obtain ⟨hA1, ha0, ha1⟩ := hId.inv_id
        have hteq := (TmEq.com_id hA1 ha0 ha1 ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_quot =>
        obtain ⟨hQuot, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        obtain ⟨hA1, hR1⟩ := hQuot.inv_quot
        have hteq := (TmEq.com_quot hA1 hR1 ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .com_pushout =>
        obtain ⟨hPush, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
        obtain ⟨hA1, hB1, hC1, hf1, hg1⟩ := hPush.inv_pushout
        have hteq := (TmEq.com_pushout hA1 hB1 hC1 hf1 hg1 ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .fhcom_refl =>
        obtain ⟨hDisc, hAwf, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
        have hteq := (TmEq.fhcom_refl hDisc (.refl _) hAwf ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
    | .fhcom_face (r' := r'0) hφ =>
        obtain ⟨hDisc, hAwf, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
        have hteq := (TmEq.fhcom_face (r' := r'0) hDisc (extCofSatBool_id_sound hφ) hAwf ht1 hb hcap).conv hEq
        exact ⟨hteq, (hteq.hasTypes hSig).2⟩
end

/-! ### 3b. Parallel Term-Substitution Closure (`TyRed.tsubst`, `TmRed.tsubst`) -/

private theorem tm_closedShift_tsubst {d m n : Nat} (t : Tm 0 0) (γ : TSub d m n) :
    (t.closedShift (d := d) (n := n)).tsubst γ = t.closedShift (d := d) (n := m) := by
  unfold Tm.closedShift
  rw [Tm.tsubst_tren]
  have hcomp : (fun i : Fin 0 => γ (TRen.closed i)) = TSub.ofRen TRen.closed :=
    funext (fun i => Fin.elim0 i)
  rw [hcomp, Tm.tsubst_ofRen]

private theorem tm_tsubst1_tsubst' {d m n : Nat} (t : Tm d (n + 1)) (u : Tm d n) (γ : TSub d m n) :
    (t.tsubst1 u).tsubst γ = (t.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ) := by
  rw [Tm.tsubst1, Tm.tsubst1, Tm.tsubst_comp, Tm.tsubst_comp]
  congr 1; funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.single, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_tsubst2_tsubst' {d m n : Nat} (s : Tm d (n + 2)) (u1 u0 : Tm d n) (γ : TSub d m n) :
    (s.tsubst2 u1 u0).tsubst γ = (s.tsubst (TSub.lift2 γ)).tsubst2 (u1.tsubst γ) (u0.tsubst γ) := by
  rw [Tm.tsubst2, Tm.tsubst2, Tm.tsubst_comp, Tm.tsubst_comp]
  congr 1; funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun j => ?_) y
  simp only [TSub.comp, TSub.lift2, TSub.lift, Fin.cases_succ, Tm.tsubst_tren, Tm.tren_comp]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_tsubst3_tsubst' {d m n : Nat} (s : Tm d (n + 3)) (u2 u1 u0 : Tm d n) (γ : TSub d m n) :
    (s.tsubst3 u2 u1 u0).tsubst γ =
      (s.tsubst (TSub.lift3 γ)).tsubst3 (u2.tsubst γ) (u1.tsubst γ) (u0.tsubst γ) := by
  rw [Tm.tsubst3, Tm.tsubst3, Tm.tsubst_comp, Tm.tsubst_comp]
  congr 1; funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun z => ?_) y
  refine Fin.cases rfl (fun j => ?_) z
  simp only [TSub.comp, TSub.lift3, TSub.lift2, TSub.lift, Fin.cases_succ, Tm.tsubst_tren, Tm.tren_comp]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_dsubst1_tsubst' {d m n : Nat} (t : Tm (d + 1) n) (r : Dim d) (γ : TSub d m n) :
    (t.dsubst1 r).tsubst γ = (t.tsubst (TSub.dshift γ)).dsubst1 r := by
  rw [Tm.dsubst1, Tm.dsubst1, Tm.tsubst_dsubst_comm]
  congr 1; funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

mutual
  theorem TyRed.tsubst {S : Sig} {d m n : Nat} {A A' : Ty d n}
      (h : TyRed S A A') (γ : TSub d m n) : TyRed S (A.tsubst γ) (A'.tsubst γ) := by
    match h with
    | .refl => exact .refl
    | .trans h1 h2 => exact .trans (TyRed.tsubst h1 γ) (TyRed.tsubst h2 γ)
    | .sum h1 h2 => exact .sum (TyRed.tsubst h1 γ) (TyRed.tsubst h2 γ)
    | .pi h1 h2 => exact .pi (TyRed.tsubst h1 γ) (TyRed.tsubst h2 (TSub.lift γ))
    | .sigma h1 h2 => exact .sigma (TyRed.tsubst h1 γ) (TyRed.tsubst h2 (TSub.lift γ))
    | .list h1 => exact .list (TyRed.tsubst h1 γ)
    | .susp h1 => exact .susp (TyRed.tsubst h1 γ)
    | .trunc h1 => exact .trunc (TyRed.tsubst h1 γ)
    | .quot h1 h2 => exact .quot (TyRed.tsubst h1 γ) (TyRed.tsubst h2 (TSub.lift2 γ))
    | .pushout h1 h2 h3 h4 h5 =>
        exact .pushout (TyRed.tsubst h1 γ) (TyRed.tsubst h2 γ) (TyRed.tsubst h3 γ)
          (TmRed.tsubst h4 γ) (TmRed.tsubst h5 γ)
    | .el_cong hr => exact .el_cong (TmRed.tsubst hr γ)
    | .el_cEmpty => exact .el_cEmpty
    | .el_cUnit => exact .el_cUnit
    | .el_cBool => exact .el_cBool
    | .el_cNat => exact .el_cNat
    | .el_cU => exact .el_cU
    | .el_cSum => exact .el_cSum
    | .el_cPi => exact .el_cPi
    | .el_cSigma => exact .el_cSigma
    | .el_cPathP => exact .el_cPathP
    | .el_cGlue => exact .el_cGlue
    | .el_cList => exact .el_cList
    | .el_cS1 => exact .el_cS1
    | .el_cSusp => exact .el_cSusp
    | .el_cTrunc => exact .el_cTrunc
    | .el_cId => exact .el_cId
    | .el_cQuot => exact .el_cQuot
    | .el_cPushout => exact .el_cPushout
    | .el_lift => exact .el_lift
    | .glue_face hφ => exact .glue_face hφ

  theorem TmRed.tsubst {S : Sig} {d m n : Nat} {t t' : Tm d n}
      (h : TmRed S t t') (γ : TSub d m n) : TmRed S (t.tsubst γ) (t'.tsubst γ) := by
    match h with
    | .refl => exact .refl
    | .trans h1 h2 => exact .trans (TmRed.tsubst h1 γ) (TmRed.tsubst h2 γ)
    | .const_def hc hlen =>
        simp only [Tm.tsubst]
        rw [tm_closedShift_tsubst]
        exact .const_def hc hlen
    | .ann_beta => exact .ann_beta
    | .app_step hr => exact .app_step (TmRed.tsubst hr γ)
    | .pi_beta =>
        simp only [Tm.tsubst]
        rw [tm_tsubst1_tsubst']
        exact .pi_beta
    | .fst_step hr => exact .fst_step (TmRed.tsubst hr γ)
    | .sigma_fst => exact .sigma_fst
    | .snd_step hr => exact .snd_step (TmRed.tsubst hr γ)
    | .sigma_snd => exact .sigma_snd
    | .papp_step hr => exact .papp_step (TmRed.tsubst hr γ)
    | .papp_plam =>
        simp only [Tm.tsubst]
        rw [tm_dsubst1_tsubst']
        exact .papp_plam
    | .boolRec_step hr => exact .boolRec_step (TmRed.tsubst hr γ)
    | .boolRec_true => exact .boolRec_true
    | .boolRec_false => exact .boolRec_false
    | .natRec_step hr => exact .natRec_step (TmRed.tsubst hr γ)
    | .natRec_zero => exact .natRec_zero
    | .natRec_succ =>
        simp only [Tm.tsubst]
        rw [tm_tsubst2_tsubst']
        exact .natRec_succ
    | .natRec_natLit_zero => exact .natRec_natLit_zero
    | .natRec_natLit_succ =>
        simp only [Tm.tsubst]
        rw [tm_tsubst2_tsubst']
        exact .natRec_natLit_succ
    | .sumRec_step hr => exact .sumRec_step (TmRed.tsubst hr γ)
    | .sumRec_inl =>
        simp only [Tm.tsubst]
        rw [tm_tsubst1_tsubst']
        exact .sumRec_inl
    | .sumRec_inr =>
        simp only [Tm.tsubst]
        rw [tm_tsubst1_tsubst']
        exact .sumRec_inr
    | .listRec_step hr => exact .listRec_step (TmRed.tsubst hr γ)
    | .listRec_nil => exact .listRec_nil
    | .listRec_cons =>
        simp only [Tm.tsubst]
        rw [tm_tsubst3_tsubst']
        exact .listRec_cons
    | .loop_zero => exact .loop_zero
    | .loop_one => exact .loop_one
    | .s1Rec_step hr => exact .s1Rec_step (TmRed.tsubst hr γ)
    | .s1Rec_base => exact .s1Rec_base
    | .s1Rec_loop =>
        simp only [Tm.tsubst]
        rw [tm_dsubst1_tsubst']
        exact .s1Rec_loop
    | .s1Rec_fhcom =>
        simp only [Tm.tsubst]
        rw [s1RecFhcomReduct_tsubst]
        exact .s1Rec_fhcom
    | .merid_zero => exact .merid_zero
    | .merid_one => exact .merid_one
    | .suspRec_step hr => exact .suspRec_step (TmRed.tsubst hr γ)
    | .suspRec_north => exact .suspRec_north
    | .suspRec_south => exact .suspRec_south
    | .suspRec_merid =>
        simp only [Tm.tsubst]
        have hL : TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
          funext x; refine Fin.cases rfl (fun j => ?_) x
          simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]
        rw [tm_tsubst1_tsubst', tm_dsubst1_tsubst', hL]
        exact .suspRec_merid
    | .suspRec_fhcom =>
        simp only [Tm.tsubst]
        rw [suspRecFhcomReduct_tsubst]
        exact .suspRec_fhcom
    | .coeSusp_refl => exact .coeSusp_refl
    | .coeSusp_step hr => exact .coeSusp_step (TmRed.tsubst hr γ)
    | .coeSusp_north => exact .coeSusp_north
    | .coeSusp_south => exact .coeSusp_south
    | .coeSusp_merid =>
        simp only [Tm.coe, Tm.tsubst]
        exact .coeSusp_merid
    | .coeSusp_fhcom =>
        simp only [Tm.tsubst]
        rw [coeSuspFhcomReduct_tsubst]
        exact .coeSusp_fhcom
    | .squash_zero => exact .squash_zero
    | .squash_one => exact .squash_one
    | .truncRec_step hr => exact .truncRec_step (TmRed.tsubst hr γ)
    | .truncRec_inTrunc =>
        simp only [Tm.tsubst]
        rw [tm_tsubst1_tsubst']
        exact .truncRec_inTrunc
    | .truncRec_squash =>
        simp only [Tm.tsubst]
        rw [truncRecSquashReduct_tsubst]
        exact .truncRec_squash
    | .truncRec_fhcom (A0 := A0) =>
        simp only [Tm.tsubst]
        rw [truncRecFhcomReduct_tsubst]
        exact .truncRec_fhcom
    | .coeTrunc_refl => exact .coeTrunc_refl
    | .coeTrunc_step hr => exact .coeTrunc_step (TmRed.tsubst hr γ)
    | .coeTrunc_inTrunc =>
        simp only [Tm.coe, Tm.tsubst]
        exact .coeTrunc_inTrunc
    | .coeTrunc_squash => exact .coeTrunc_squash
    | .coeTrunc_fhcom =>
        simp only [Tm.tsubst]
        rw [coeTruncFhcomReduct_tsubst]
        exact .coeTrunc_fhcom
    | .idRec_step hr => exact .idRec_step (TmRed.tsubst hr γ)
    | .idRec_idIn =>
        simp only [Tm.tsubst]
        rw [idRecIdInReduct_tsubst]
        exact .idRec_idIn
    | .idRec_fhcom =>
        simp only [Tm.tsubst]
        rw [idRecFhcomReduct_tsubst]
        exact .idRec_fhcom
    | .coeId_refl => exact .coeId_refl
    | .coeId_step hr => exact .coeId_step (TmRed.tsubst hr γ)
    | .coeId_idIn =>
        simp only [Tm.tsubst]
        rw [coeIdIdInReduct_tsubst]
        exact .coeId_idIn
    | .coeId_fhcom =>
        simp only [Tm.tsubst]
        rw [coeIdFhcomReduct_tsubst]
        exact .coeId_fhcom
    | .quotEq_zero => exact .quotEq_zero
    | .quotEq_one => exact .quotEq_one
    | .quotTrunc_r0 => exact .quotTrunc_r0
    | .quotTrunc_r1 => exact .quotTrunc_r1
    | .quotTrunc_s0 => exact .quotTrunc_s0
    | .quotTrunc_s1 => exact .quotTrunc_s1
    | .quotRec_step hr => exact .quotRec_step (TmRed.tsubst hr γ)
    | .quotRec_quotIn =>
        simp only [Tm.tsubst]
        rw [tm_tsubst1_tsubst']
        exact .quotRec_quotIn
    | .quotRec_quotEq =>
        simp only [Tm.tsubst]
        rw [quotRecEqReduct_tsubst]
        exact .quotRec_quotEq
    | .quotRec_quotTrunc =>
        simp only [Tm.tsubst]
        rw [quotRecTruncReduct_tsubst]
        exact .quotRec_quotTrunc
    | .quotRec_fhcom =>
        simp only [Tm.tsubst]
        rw [quotRecFhcomReduct_tsubst]
        exact .quotRec_fhcom
    | .coeQuot_refl => exact .coeQuot_refl
    | .coeQuot_step hr => exact .coeQuot_step (TmRed.tsubst hr γ)
    | .coeQuot_quotIn =>
        simp only [Tm.coe, Tm.tsubst]
        exact .coeQuot_quotIn
    | .coeQuot_quotEq =>
        simp only [Tm.tsubst]
        rw [coeQuotEqReduct_tsubst]
        exact .coeQuot_quotEq
    | .coeQuot_quotTrunc =>
        simp only [Tm.tsubst]
        rw [coeQuotTruncReduct_tsubst]
        exact .coeQuot_quotTrunc
    | .coeQuot_fhcom =>
        simp only [Tm.tsubst]
        rw [coeQuotFhcomReduct_tsubst]
        exact .coeQuot_fhcom
    | .glueP_zero => exact .glueP_zero
    | .glueP_one => exact .glueP_one
    | .pushoutRec_step hr => exact .pushoutRec_step (TmRed.tsubst hr γ)
    | .pushoutRec_inlP =>
        simp only [Tm.tsubst]
        rw [tm_tsubst1_tsubst']
        exact .pushoutRec_inlP
    | .pushoutRec_inrP =>
        simp only [Tm.tsubst]
        rw [tm_tsubst1_tsubst']
        exact .pushoutRec_inrP
    | .pushoutRec_glueP =>
        simp only [Tm.tsubst]
        rw [tm_tsubst1_tsubst', tm_dsubst1_tsubst']
        have hL : TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
          funext x; refine Fin.cases rfl (fun j => ?_) x
          simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]
        rw [hL]
        exact .pushoutRec_glueP
    | .pushoutRec_fhcom =>
        simp only [Tm.tsubst]
        rw [pushoutRecFhcomReduct_tsubst]
        exact .pushoutRec_fhcom
    | .coePushout_refl => exact .coePushout_refl
    | .coePushout_step hr => exact .coePushout_step (TmRed.tsubst hr γ)
    | .coePushout_inlP =>
        simp only [Tm.coe, Tm.tsubst]
        exact .coePushout_inlP
    | .coePushout_inrP =>
        simp only [Tm.coe, Tm.tsubst]
        exact .coePushout_inrP
    | .coePushout_glueP =>
        simp only [Tm.tsubst]
        rw [coePushoutGlueReduct_tsubst]
        exact .coePushout_glueP
    | .coePushout_fhcom =>
        simp only [Tm.tsubst]
        rw [coePushoutFhcomReduct_tsubst]
        exact .coePushout_fhcom
    | .split_l hφ => exact .split_l hφ
    | .split_r hψ => exact .split_r hψ
    | .lift_step hr => exact .lift_step (TmRed.tsubst hr γ)
    | .lift_cEmpty => exact .lift_cEmpty
    | .lift_cUnit => exact .lift_cUnit
    | .lift_cBool => exact .lift_cBool
    | .lift_cNat => exact .lift_cNat
    | .lift_cU => exact .lift_cU
    | .lift_cSum => exact .lift_cSum
    | .lift_cPi => exact .lift_cPi
    | .lift_cSigma => exact .lift_cSigma
    | .lift_cPathP => exact .lift_cPathP
    | .lift_cGlue => exact .lift_cGlue
    | .lift_cList => exact .lift_cList
    | .lift_cS1 => exact .lift_cS1
    | .lift_cSusp => exact .lift_cSusp
    | .lift_cTrunc => exact .lift_cTrunc
    | .lift_cId => exact .lift_cId
    | .lift_cQuot => exact .lift_cQuot
    | .lift_cPushout => exact .lift_cPushout
    | .cGlue_face hφ => exact .cGlue_face hφ
    | .glueTm_face hφ => exact .glueTm_face hφ
    | .unglue_step hr => exact .unglue_step (TmRed.tsubst hr γ)
    | .unglue_face hφ => exact .unglue_face hφ
    | .unglue_beta => exact .unglue_beta
    | .com_ty_step hA => exact .com_ty_step (TyRed.tsubst hA (TSub.dshift γ))
    | .com_refl => exact .com_refl
    | .com_face hφ =>
        simp only [Tm.tsubst]
        rw [tm_dsubst1_tsubst']
        exact .com_face hφ
    | .com_u =>
        simp only [Tm.tsubst]
        rw [comUReduct_tsubst]
        exact .com_u
    | .com_glue =>
        simp only [Tm.tsubst]
        rw [comGlueReduct_tsubst]
        exact .com_glue
    | .com_pi =>
        simp only [Tm.tsubst]
        rw [comPiReduct_tsubst]
        exact .com_pi
    | .com_sigma =>
        simp only [Tm.tsubst]
        rw [comSigmaReduct_tsubst]
        exact .com_sigma
    | .com_s1 => exact .com_s1
    | .com_susp =>
        simp only [Tm.tsubst]
        rw [comSuspReduct_tsubst]
        exact .com_susp
    | .com_trunc =>
        simp only [Tm.tsubst]
        rw [comTruncReduct_tsubst]
        exact .com_trunc
    | .com_id =>
        simp only [Tm.tsubst]
        rw [comIdReduct_tsubst]
        exact .com_id
    | .com_quot =>
        simp only [Tm.tsubst]
        rw [comQuotReduct_tsubst]
        exact .com_quot
    | .com_pushout =>
        simp only [Tm.tsubst]
        rw [comPushoutReduct_tsubst]
        exact .com_pushout
    | .fhcom_refl => exact .fhcom_refl
    | .fhcom_face hφ =>
        simp only [Tm.tsubst]
        rw [tm_dsubst1_tsubst']
        exact .fhcom_face hφ
end

/-! ## 4. Fuel-Bounded Open Weak-Head & Type Normalizers (`extWhnfTy`, `extWhnfTm`, `extNormTy`) -/

mutual
  /-- Fuel-bounded open type weak-head normalizer for Stage 1 extraction (zero `Kernel` imports).
      Decodes `El` on canonical universe codes + `lift`, and reduces `Glue` when `φ` holds statically. -/
  def extWhnfTy : Nat → Sig → {d n : Nat} → Ty d n → Option (Ty d n)
    | 0, _, _, _, _ => none
    | fuel + 1, S, _, _, A =>
        match A with
        | .el a =>
            (extWhnfTm fuel S a).bind fun a' =>
              match a' with
              | .cEmpty _ => some .empty
              | .cUnit _ => some .unit
              | .cBool _ => some .bool
              | .cNat _ => some .nat
              | .cU _ j => some (.u j)
              | .cSum x y => some (.sum (.el x) (.el y))
              | .cPi x y => some (.pi (.el x) (.el y))
              | .cSigma x y => some (.sigma (.el x) (.el y))
              | .cPathP x x0 x1 => some (.pathP (.el x) x0 x1)
              | .cGlue φ t e b => extWhnfTy fuel S (.glue φ (.el t) e (.el b))
              | .cList x => some (.list (.el x))
              | .cS1 _ => some .s1
              | .cSusp x => some (.susp (.el x))
              | .cTrunc x => some (.trunc (.el x))
              | .cId x x0 x1 => some (.id (.el x) x0 x1)
              | .cQuot x r => some (.quot (.el x) (.el r))
              | .cPushout a b c f g => some (.pushout (.el a) (.el b) (.el c) f g)
              | .lift x => extWhnfTy fuel S (.el x)
              | _ => some (.el a')
        | .glue φ T e B =>
            if extCofSatBool DSub.id φ then
              extWhnfTy fuel S T
            else
              some (.glue φ T e B)
        | _ => some A

  /-- Fuel-bounded open `defDecl`-only term weak-head normalizer for Stage 1 extraction.
      Unfolds only transparent `defDecl` constants; leaves `opaqueDecl` and `axiomDecl` stuck. -/
  def extWhnfTm : Nat → Sig → {d n : Nat} → Tm d n → Option (Tm d n)
    | 0, _, _, _, _ => none
    | fuel + 1, S, _, _, .const c ls =>
        match S.lookup c with
        | some ⟨_, .defDecl body, u⟩ =>
            if ls.length = u then extWhnfTm fuel S (body.lsubst ls).closedShiftFast
            else some (.const c ls)
        | _ => some (.const c ls)
    | fuel + 1, S, _, _, .ann e _ => extWhnfTm fuel S e
    | fuel + 1, S, _, _, .app f u =>
        let sp := peelApps f [u]
        (extWhnfTm fuel S sp.1).bind fun head' =>
          match betaSpineStep head' #[] rfl sp.2 with
          | some (reduced, rem) => extWhnfTm fuel S (mkApps reduced rem)
          | none => some (mkApps head' sp.2)
    | fuel + 1, S, _, _, .fst p =>
        (extWhnfTm fuel S p).bind fun p' =>
          match p' with
          | .pair a _ => extWhnfTm fuel S a
          | _ => some (.fst p')
    | fuel + 1, S, _, _, .snd p =>
        (extWhnfTm fuel S p).bind fun p' =>
          match p' with
          | .pair _ b => extWhnfTm fuel S b
          | _ => some (.snd p')
    | fuel + 1, S, _, _, .papp p r =>
        (extWhnfTm fuel S p).bind fun p' =>
          match p' with
          | .plam body => extWhnfTm fuel S (body.dsubst1Fast r)
          | _ => some (.papp p' r)
    | fuel + 1, S, _, _, .boolRec C s u0 u1 =>
        (extWhnfTm fuel S s).bind fun s' =>
          match s' with
          | .true => extWhnfTm fuel S u0
          | .false => extWhnfTm fuel S u1
          | _ => some (.boolRec C s' u0 u1)
    | fuel + 1, S, _, _, .natRec C z step s =>
        (extWhnfTm fuel S s).bind fun s' =>
          match s' with
          | .zero => extWhnfTm fuel S z
          | .succ k => extWhnfTm fuel S (step.tsubst2Fast k (.natRec C z step k))
          | .natLit 0 => extWhnfTm fuel S z
          | .natLit (k + 1) => extWhnfTm fuel S (step.tsubst2Fast (.natLit k) (.natRec C z step (.natLit k)))
          | _ => some (.natRec C z step s')
    | fuel + 1, S, _, _, .sumRec C u v s =>
        (extWhnfTm fuel S s).bind fun s' =>
          match s' with
          | .inl a => extWhnfTm fuel S (u.tsubst1Fast a)
          | .inr b => extWhnfTm fuel S (v.tsubst1Fast b)
          | _ => some (.sumRec C u v s')
    | fuel + 1, S, _, _, .listRec C z c xs =>
        (extWhnfTm fuel S xs).bind fun xs' =>
          match xs' with
          | .nil => extWhnfTm fuel S z
          | .cons h t => extWhnfTm fuel S (c.tsubst3Fast h t (.listRec C z c t))
          | _ => some (.listRec C z c xs')
    | _ + 1, _, _, _, .loop r =>
        match r with
        | .zero => some .base
        | .one => some .base
        | .var i => some (.loop (.var i))
    | fuel + 1, S, _, _, .s1Rec C b l x =>
        (extWhnfTm fuel S x).bind fun x' =>
          match x' with
          | .base => extWhnfTm fuel S b
          | .loop r => extWhnfTm fuel S (l.dsubst1Fast r)
          | .fhcom .s1 r r' φ u a => extWhnfTm fuel S (s1RecFhcomReduct C b l r r' φ u a)
          | _ => some (.s1Rec C b l x')
    | _ + 1, _, _, _, .merid a r =>
        match r with
        | .zero => some .north
        | .one => some .south
        | .var i => some (.merid a (.var i))
    | fuel + 1, S, _, _, .suspRec C nTerm sTerm m x =>
        (extWhnfTm fuel S x).bind fun x' =>
          match x' with
          | .north => extWhnfTm fuel S nTerm
          | .south => extWhnfTm fuel S sTerm
          | .merid a r => extWhnfTm fuel S ((m.dsubst1Fast r).tsubst1Fast a)
          | .fhcom (.susp A0) r r' φ u a =>
              extWhnfTm fuel S (suspRecFhcomReduct A0 C nTerm sTerm m r r' φ u a)
          | _ => some (.suspRec C nTerm sTerm m x')
    | fuel + 1, S, _, _, .coeSusp A r r' b =>
        if r = r' then extWhnfTm fuel S b
        else
          (extWhnfTm fuel S b).bind fun b' =>
            match b' with
            | .north => some .north
            | .south => some .south
            | .merid a s => extWhnfTm fuel S (.merid (Tm.coe A r r' a) s)
            | .fhcom (.susp _) s s' ψ v c =>
                extWhnfTm fuel S (coeSuspFhcomReduct A r r' s s' ψ v c)
            | _ => some (.coeSusp A r r' b')
    | fuel + 1, S, _, _, .squash x y r =>
        match r with
        | .zero => extWhnfTm fuel S x
        | .one => extWhnfTm fuel S y
        | .var i => some (.squash x y (.var i))
    | fuel + 1, S, _, _, .truncRec C f sq x =>
        (extWhnfTm fuel S x).bind fun x' =>
          match x' with
          | .inTrunc a => extWhnfTm fuel S (f.tsubst1Fast a)
          | .squash x0 y0 r => extWhnfTm fuel S (truncRecSquashReduct C f sq x0 y0 r)
          | .fhcom (.trunc A0) r r' φ u a =>
              extWhnfTm fuel S (truncRecFhcomReduct A0 C f sq r r' φ u a)
          | _ => some (.truncRec C f sq x')
    | fuel + 1, S, _, _, .coeTrunc A r r' b =>
        if r = r' then extWhnfTm fuel S b
        else
          (extWhnfTm fuel S b).bind fun b' =>
            match b' with
            | .inTrunc a => some (.inTrunc (Tm.coe A r r' a))
            | .squash x y s =>
                extWhnfTm fuel S (.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) s)
            | .fhcom (.trunc _) s s' ψ v c =>
                extWhnfTm fuel S (coeTruncFhcomReduct A r r' s s' ψ v c)
            | _ => some (.coeTrunc A r r' b')
    | fuel + 1, S, _, _, .idRec A a0 C dTerm e =>
        (extWhnfTm fuel S e).bind fun e' =>
          match e' with
          | .idIn φ p => extWhnfTm fuel S (idRecIdInReduct A a0 C dTerm φ p)
          | .fhcom (.id _ _ a1') r r' φ u a =>
              extWhnfTm fuel S (idRecFhcomReduct A a0 a1' C dTerm r r' φ u a)
          | _ => some (.idRec A a0 C dTerm e')
    | fuel + 1, S, _, _, .coeId A a0 a1 r r' b =>
        if r = r' then extWhnfTm fuel S b
        else
          (extWhnfTm fuel S b).bind fun b' =>
            match b' with
            | .idIn φ p => extWhnfTm fuel S (coeIdIdInReduct A a0 a1 r r' φ p)
            | .fhcom (.id _ _ _) s s' ψ v c =>
                extWhnfTm fuel S (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c)
            | _ => some (.coeId A a0 a1 r r' b')
    | fuel + 1, S, _, _, .quotEq a0 a1 rel r =>
        match r with
        | .zero => extWhnfTm fuel S (.quotIn a0)
        | .one => extWhnfTm fuel S (.quotIn a1)
        | .var i => some (.quotEq a0 a1 rel (.var i))
    | fuel + 1, S, _, _, .quotTrunc x y p q r s =>
        match r with
        | .zero => extWhnfTm fuel S (.papp p s)
        | .one => extWhnfTm fuel S (.papp q s)
        | .var i =>
            match s with
            | .zero => extWhnfTm fuel S x
            | .one => extWhnfTm fuel S y
            | .var j => some (.quotTrunc x y p q (.var i) (.var j))
    | fuel + 1, S, _, _, .quotRec C f eq tr x =>
        (extWhnfTm fuel S x).bind fun x' =>
          match x' with
          | .quotIn a => extWhnfTm fuel S (f.tsubst1Fast a)
          | .quotEq a0 a1 rel r => extWhnfTm fuel S (quotRecEqReduct eq a0 a1 rel r)
          | .quotTrunc x0 y0 p0 q0 r s =>
              extWhnfTm fuel S (quotRecTruncReduct C f eq tr x0 y0 p0 q0 r s)
          | .fhcom (.quot A0 R0) r r' φ u a =>
              extWhnfTm fuel S (quotRecFhcomReduct A0 R0 C f eq tr r r' φ u a)
          | _ => some (.quotRec C f eq tr x')
    | fuel + 1, S, _, _, .coeQuot A R r r' b =>
        if r = r' then extWhnfTm fuel S b
        else
          (extWhnfTm fuel S b).bind fun b' =>
            match b' with
            | .quotIn a => some (.quotIn (Tm.coe A r r' a))
            | .quotEq a0 a1 rel s =>
                extWhnfTm fuel S (coeQuotEqReduct A R r r' a0 a1 rel s)
            | .quotTrunc x y p q s1 s2 =>
                extWhnfTm fuel S (coeQuotTruncReduct A R r r' x y p q s1 s2)
            | .fhcom (.quot _ _) s s' ψ v c =>
                extWhnfTm fuel S (coeQuotFhcomReduct A R r r' s s' ψ v c)
            | _ => some (.coeQuot A R r r' b')
    | fuel + 1, S, _, _, .glueP f g c r =>
        match r with
        | .zero => extWhnfTm fuel S (.inlP (.app f c))
        | .one => extWhnfTm fuel S (.inrP (.app g c))
        | .var i => some (.glueP f g c (.var i))
    | fuel + 1, S, _, _, .pushoutRec M fl fr fg x =>
        (extWhnfTm fuel S x).bind fun x' =>
          match x' with
          | .inlP a => extWhnfTm fuel S (fl.tsubst1Fast a)
          | .inrP b => extWhnfTm fuel S (fr.tsubst1Fast b)
          | .glueP _ _ c r => extWhnfTm fuel S ((fg.dsubst1Fast r).tsubst1Fast c)
          | .fhcom (.pushout A0 B0 C0 f0 g0) r r' φ u a =>
              extWhnfTm fuel S (pushoutRecFhcomReduct A0 B0 C0 f0 g0 M fl fr fg r r' φ u a)
          | _ => some (.pushoutRec M fl fr fg x')
    | fuel + 1, S, _, _, .coePushout A B C f g r r' b =>
        if r = r' then extWhnfTm fuel S b
        else
          (extWhnfTm fuel S b).bind fun b' =>
            match b' with
            | .inlP a => some (.inlP (Tm.coe A r r' a))
            | .inrP b0 => some (.inrP (Tm.coe B r r' b0))
            | .glueP _ _ c s =>
                extWhnfTm fuel S (coePushoutGlueReduct A B C f g r r' c s)
            | .fhcom (.pushout _ _ _ _ _) s s' ψ v c =>
                extWhnfTm fuel S (coePushoutFhcomReduct A B C f g r r' s s' ψ v c)
            | _ => some (.coePushout A B C f g r r' b')
    | _ + 1, _, _, _, .coeHit (A@(.leaf _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.unOp .list _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.sum _ _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.binder _ _ _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.pathP _ _ _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.el _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.glue _ _ _ _)) r r' b =>
        some (.coeHit A r r' b)
    | fuel + 1, S, _, _, .split φ u1 ψ u2 =>
        if extCofSatBool DSub.id φ then extWhnfTm fuel S u1
        else if extCofSatBool DSub.id ψ then extWhnfTm fuel S u2
        else some (.split φ u1 ψ u2)
    | fuel + 1, S, _, _, .lift a =>
        (extWhnfTm fuel S a).bind fun a' =>
          match a' with
          | .cEmpty l => some (.cEmpty (.succ l))
          | .cUnit l => some (.cUnit (.succ l))
          | .cBool l => some (.cBool (.succ l))
          | .cNat l => some (.cNat (.succ l))
          | .cU l j => some (.cU (.succ l) j)
          | .cSum x y => some (.cSum (.lift x) (.lift y))
          | .cPi x y => some (.cPi (.lift x) (.lift y))
          | .cSigma x y => some (.cSigma (.lift x) (.lift y))
          | .cPathP x x0 x1 => some (.cPathP (.lift x) x0 x1)
          | .cGlue φ u e b => extWhnfTm fuel S (.cGlue φ (.lift u) e (.lift b))
          | .cList x => some (.cList (.lift x))
          | .cS1 l => some (.cS1 (.succ l))
          | .cSusp x => some (.cSusp (.lift x))
          | .cTrunc x => some (.cTrunc (.lift x))
          | .cId x x0 x1 => some (.cId (.lift x) x0 x1)
          | .cQuot x r => some (.cQuot (.lift x) (.lift r))
          | .cPushout a b c f g => some (.cPushout (.lift a) (.lift b) (.lift c) f g)
          | _ => some (.lift a')
    | fuel + 1, S, _, _, .cGlue φ u e b =>
        if extCofSatBool DSub.id φ then extWhnfTm fuel S u
        else some (.cGlue φ u e b)
    | fuel + 1, S, _, _, .glueTm φ T e B u a =>
        if extCofSatBool DSub.id φ then extWhnfTm fuel S u
        else some (.glueTm φ T e B u a)
    | fuel + 1, S, _, _, .unglue φ e B g =>
        if extCofSatBool DSub.id φ then
          extWhnfTm fuel S (.app (.fst e) g)
        else
          (extWhnfTm fuel S g).bind fun g' =>
            match g' with
            | .glueTm φ' _ e' B' _ a =>
                if φ' = φ && e' = e && B' = B then extWhnfTm fuel S a
                else some (.unglue φ e B g')
            | _ => some (.unglue φ e B g')
    | fuel + 1, S, _, _, .com A r r' φ u b =>
        if r = r' then extWhnfTm fuel S b
        else if extCofSatBool DSub.id φ then extWhnfTm fuel S (u.dsubst1Fast r')
        else
          (extWhnfTy fuel S A).bind fun A' =>
            match A' with
            | .u _ => extWhnfTm fuel S (comUReduct r r' φ u b)
            | .glue α T e B => extWhnfTm fuel S (comGlueReduct α T e B r r' φ u b)
            | .pi A1 B1 => extWhnfTm fuel S (comPiReduct A1 B1 r r' φ u b)
            | .sigma A1 B1 => extWhnfTm fuel S (comSigmaReduct A1 B1 r r' φ u b)
            | .s1 => extWhnfTm fuel S (.fhcom .s1 r r' φ u b)
            | .susp A0 => extWhnfTm fuel S (comSuspReduct A0 r r' φ u b)
            | .trunc A0 => extWhnfTm fuel S (comTruncReduct A0 r r' φ u b)
            | .id A0 a0 a1 => extWhnfTm fuel S (comIdReduct A0 a0 a1 r r' φ u b)
            | .quot A0 R0 => extWhnfTm fuel S (comQuotReduct A0 R0 r r' φ u b)
            | .pushout A0 B0 C0 f0 g0 => extWhnfTm fuel S (comPushoutReduct A0 B0 C0 f0 g0 r r' φ u b)
            | _ => some (.com A' r r' φ u b)
    | fuel + 1, S, _, _, .fhcom A r r' φ u b =>
        if r = r' then extWhnfTm fuel S b
        else if extCofSatBool DSub.id φ then extWhnfTm fuel S (u.dsubst1Fast r')
        else some (.fhcom A r r' φ u b)
    | _ + 1, _, _, _, .var i => some (.var i)
    | _ + 1, _, _, _, .emptyRec C t => some (.emptyRec C t)
    | _ + 1, _, _, _, .tt => some .tt
    | _ + 1, _, _, _, .true => some .true
    | _ + 1, _, _, _, .false => some .false
    | _ + 1, _, _, _, .zero => some .zero
    | _ + 1, _, _, _, .natLit k => some (.natLit k)
    | _ + 1, _, _, _, .succ k => some (.succ k)
    | _ + 1, _, _, _, .inl a => some (.inl a)
    | _ + 1, _, _, _, .inr b => some (.inr b)
    | _ + 1, _, _, _, .lam A b => some (.lam A b)
    | _ + 1, _, _, _, .pair a b => some (.pair a b)
    | _ + 1, _, _, _, .plam b => some (.plam b)
    | _ + 1, _, _, _, .abort => some .abort
    | _ + 1, _, _, _, .cEmpty l => some (.cEmpty l)
    | _ + 1, _, _, _, .cUnit l => some (.cUnit l)
    | _ + 1, _, _, _, .cBool l => some (.cBool l)
    | _ + 1, _, _, _, .cNat l => some (.cNat l)
    | _ + 1, _, _, _, .cU l j => some (.cU l j)
    | _ + 1, _, _, _, .cSum a b => some (.cSum a b)
    | _ + 1, _, _, _, .cPi a b => some (.cPi a b)
    | _ + 1, _, _, _, .cSigma a b => some (.cSigma a b)
    | _ + 1, _, _, _, .cPathP a a0 a1 => some (.cPathP a a0 a1)
    | _ + 1, _, _, _, .nil => some .nil
    | _ + 1, _, _, _, .cons h tl => some (.cons h tl)
    | _ + 1, _, _, _, .cList a => some (.cList a)
    | _ + 1, _, _, _, .base => some .base
    | _ + 1, _, _, _, .cS1 l => some (.cS1 l)
    | _ + 1, _, _, _, .north => some .north
    | _ + 1, _, _, _, .south => some .south
    | _ + 1, _, _, _, .cSusp a => some (.cSusp a)
    | _ + 1, _, _, _, .inTrunc a => some (.inTrunc a)
    | _ + 1, _, _, _, .cTrunc a => some (.cTrunc a)
    | _ + 1, _, _, _, .idIn φ p => some (.idIn φ p)
    | _ + 1, _, _, _, .cId a a0 a1 => some (.cId a a0 a1)
    | _ + 1, _, _, _, .quotIn a => some (.quotIn a)
    | _ + 1, _, _, _, .cQuot a r => some (.cQuot a r)
    | _ + 1, _, _, _, .inlP a => some (.inlP a)
    | _ + 1, _, _, _, .inrP b => some (.inrP b)
    | _ + 1, _, _, _, .cPushout a b c f g => some (.cPushout a b c f g)
end

private theorem option_bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem tmRed_mkApps_step {S : Sig} {d n : Nat} {h1 h2 : Tm d n}
    (hr : TmRed S h1 h2) : ∀ (args : List (Tm d n)), TmRed S (mkApps h1 args) (mkApps h2 args)
  | [] => hr
  | _ :: us => tmRed_mkApps_step (TmRed.app_step hr) us

private theorem betaSpineStep_red {S : Sig} {d n : Nat} :
    ∀ {k : Nat} (body : Tm d (n + k)) (acc : Array (Tm d n)) (hlen : acc.size = k)
      (args : List (Tm d n)) {red : Tm d n} {rem : List (Tm d n)},
      betaSpineStep body acc hlen args = some (red, rem) →
      TmRed S (mkApps (body.tsubst (TSub.spine acc hlen)) args) (mkApps red rem)
  | k, body, acc, hlen, [], red, rem, hstep => by
      simp only [betaSpineStep] at hstep
      cases k with
      | zero => cases hstep
      | succ k' =>
          simp only [Tm.tsubstFast_eq, FastTSub.toTSub] at hstep
          injection hstep with hpair
          injection hpair with hred hrem
          subst hred; subst hrem
          exact .refl
  | k, body, acc, hlen, u :: us, red, rem, hstep => by
      simp only [betaSpineStep] at hstep
      split at hstep
      · next A b =>
          simp only [Tm.tsubst]
          have h1 : TmRed S
              (.app (.lam (A.tsubst (TSub.spine acc hlen)) (b.tsubst (TSub.lift (TSub.spine acc hlen)))) u)
              ((b.tsubst (TSub.lift (TSub.spine acc hlen))).tsubst1 u) := .pi_beta
          rw [Tm.tsubst_spine_push] at h1
          exact (tmRed_mkApps_step h1 us).trans
            (betaSpineStep_red (k := k + 1) b (acc.push u) (by simp [hlen]) us hstep)
      · cases k with
        | zero => cases hstep
        | succ k' =>
            simp only [Tm.tsubstFast_eq, FastTSub.toTSub] at hstep
            injection hstep with hpair
            injection hpair with hred hrem
            subst hred; subst hrem
            exact .refl

set_option maxHeartbeats 400000 in
mutual
  theorem extWhnfTy_red (fuel : Nat) (S : Sig) {d n : Nat} {A A' : Ty d n}
      (h : extWhnfTy fuel S A = some A') : TyRed S A A' := by
    match fuel, A with
    | 0, _ => cases h
    | fuel + 1, .el a =>
        simp only [extWhnfTy] at h
        obtain ⟨a', ha, h1⟩ := option_bind_some h
        have hra := extWhnfTm_red fuel S ha
        have hcong : TyRed S (.el a) (.el a') := .el_cong hra
        split at h1
        · cases h1; exact hcong.trans .el_cEmpty
        · cases h1; exact hcong.trans .el_cUnit
        · cases h1; exact hcong.trans .el_cBool
        · cases h1; exact hcong.trans .el_cNat
        · cases h1; exact hcong.trans .el_cU
        · cases h1; exact hcong.trans .el_cSum
        · cases h1; exact hcong.trans .el_cPi
        · cases h1; exact hcong.trans .el_cSigma
        · cases h1; exact hcong.trans .el_cPathP
        · exact (hcong.trans .el_cGlue).trans (extWhnfTy_red fuel S h1)
        · cases h1; exact hcong.trans .el_cList
        · cases h1; exact hcong.trans .el_cS1
        · cases h1; exact hcong.trans .el_cSusp
        · cases h1; exact hcong.trans .el_cTrunc
        · cases h1; exact hcong.trans .el_cId
        · cases h1; exact hcong.trans .el_cQuot
        · cases h1; exact hcong.trans .el_cPushout
        · exact (hcong.trans .el_lift).trans (extWhnfTy_red fuel S h1)
        · cases h1; exact hcong
    | fuel + 1, .glue φ T e B =>
        simp only [extWhnfTy] at h
        cases hφ : extCofSatBool DSub.id φ with
        | true =>
            simp only [hφ, ↓reduceIte] at h
            exact (TyRed.glue_face hφ).trans (extWhnfTy_red fuel S h)
        | false =>
            simp only [hφ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h; exact .refl
    | _ + 1, .leaf _ | _ + 1, .unOp _ _ | _ + 1, .sum _ _
    | _ + 1, .binder _ _ _ | _ + 1, .pathP _ _ _ | _ + 1, .id _ _ _ | _ + 1, .quot _ _
    | _ + 1, .pushout _ _ _ _ _ =>
        cases h; exact .refl

  theorem extWhnfTm_red (fuel : Nat) (S : Sig) {d n : Nat} {t t' : Tm d n}
      (h : extWhnfTm fuel S t = some t') : TmRed S t t' := by
    match fuel, t with
    | 0, _ => cases h
    | fuel + 1, .const c ls =>
        simp only [extWhnfTm] at h
        cases hc : S.lookup c with
        | none => rw [hc] at h; cases h; exact .refl
        | some decl =>
            rw [hc] at h
            cases decl with
            | mk A kind u =>
                cases kind with
                | defDecl body =>
                    dsimp only at h
                    split at h
                    · rename_i hlen
                      rw [Tm.closedShiftFast_eq] at h
                      exact (TmRed.const_def hc hlen).trans (extWhnfTm_red fuel S h)
                    · cases h; exact .refl
                | opaqueDecl _ | axiomDecl => cases h; exact .refl
    | fuel + 1, .ann e A =>
        simp only [extWhnfTm] at h
        exact TmRed.ann_beta.trans (extWhnfTm_red fuel S h)
    | fuel + 1, .app f u =>
        simp only [extWhnfTm] at h
        obtain ⟨head', hhd, h1⟩ := option_bind_some h
        have hEqApp : mkApps (peelApps f [u]).1 (peelApps f [u]).2 = .app f u :=
          mkApps_peelApps f [u]
        rw [← hEqApp]
        have hrHead : TmRed S (mkApps (peelApps f [u]).1 (peelApps f [u]).2)
            (mkApps head' (peelApps f [u]).2) :=
          tmRed_mkApps_step (extWhnfTm_red fuel S hhd) _
        cases hsp : betaSpineStep head' #[] rfl (peelApps f [u]).2 with
        | some p =>
            rcases p with ⟨reduced, rem⟩
            rw [hsp] at h1
            have hBeta := betaSpineStep_red (S := S) head' #[] rfl (peelApps f [u]).2 hsp
            rw [Tm.tsubst_spine_empty] at hBeta
            exact (hrHead.trans hBeta).trans (extWhnfTm_red fuel S h1)
        | none =>
            rw [hsp] at h1; cases h1; exact hrHead
    | fuel + 1, .fst p =>
        simp only [extWhnfTm] at h
        obtain ⟨p', hp, h1⟩ := option_bind_some h
        have hrp := TmRed.fst_step (extWhnfTm_red fuel S hp)
        split at h1
        · exact (hrp.trans .sigma_fst).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrp
    | fuel + 1, .snd p =>
        simp only [extWhnfTm] at h
        obtain ⟨p', hp, h1⟩ := option_bind_some h
        have hrp := TmRed.snd_step (extWhnfTm_red fuel S hp)
        split at h1
        · exact (hrp.trans .sigma_snd).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrp
    | fuel + 1, .papp p r =>
        simp only [extWhnfTm] at h
        obtain ⟨p', hp, h1⟩ := option_bind_some h
        have hrp := TmRed.papp_step (r := r) (extWhnfTm_red fuel S hp)
        split at h1
        · simp only [Tm.dsubst1Fast_eq] at h1
          exact (hrp.trans .papp_plam).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrp
    | fuel + 1, .boolRec C s u0 u1 =>
        simp only [extWhnfTm] at h
        obtain ⟨s', hs, h1⟩ := option_bind_some h
        have hrs := TmRed.boolRec_step (C := C) (u0 := u0) (u1 := u1) (extWhnfTm_red fuel S hs)
        split at h1
        · exact (hrs.trans .boolRec_true).trans (extWhnfTm_red fuel S h1)
        · exact (hrs.trans .boolRec_false).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrs
    | fuel + 1, .natRec C z step s =>
        simp only [extWhnfTm] at h
        obtain ⟨s', hs, h1⟩ := option_bind_some h
        have hrs := TmRed.natRec_step (C := C) (z := z) (step := step) (extWhnfTm_red fuel S hs)
        split at h1
        · exact (hrs.trans .natRec_zero).trans (extWhnfTm_red fuel S h1)
        · simp only [Tm.tsubst2Fast_eq] at h1
          exact (hrs.trans .natRec_succ).trans (extWhnfTm_red fuel S h1)
        · exact (hrs.trans .natRec_natLit_zero).trans (extWhnfTm_red fuel S h1)
        · simp only [Tm.tsubst2Fast_eq] at h1
          exact (hrs.trans .natRec_natLit_succ).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrs
    | fuel + 1, .sumRec C u v s =>
        simp only [extWhnfTm] at h
        obtain ⟨s', hs, h1⟩ := option_bind_some h
        have hrs := TmRed.sumRec_step (C := C) (u := u) (v := v) (extWhnfTm_red fuel S hs)
        split at h1
        · simp only [Tm.tsubst1Fast_eq] at h1
          exact (hrs.trans .sumRec_inl).trans (extWhnfTm_red fuel S h1)
        · simp only [Tm.tsubst1Fast_eq] at h1
          exact (hrs.trans .sumRec_inr).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrs
    | fuel + 1, .listRec C z c xs =>
        simp only [extWhnfTm] at h
        obtain ⟨xs', hxs, h1⟩ := option_bind_some h
        have hrxs := TmRed.listRec_step (C := C) (z := z) (c := c) (extWhnfTm_red fuel S hxs)
        split at h1
        · exact (hrxs.trans .listRec_nil).trans (extWhnfTm_red fuel S h1)
        · simp only [Tm.tsubst3Fast_eq] at h1
          exact (hrxs.trans .listRec_cons).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrxs
    | _ + 1, .loop r =>
        cases r with
        | zero => simp only [extWhnfTm, Option.some.injEq] at h; subst h; exact .loop_zero
        | one => simp only [extWhnfTm, Option.some.injEq] at h; subst h; exact .loop_one
        | var _ => simp only [extWhnfTm, Option.some.injEq] at h; subst h; exact .refl
    | fuel + 1, .s1Rec C b l x =>
        simp only [extWhnfTm] at h
        obtain ⟨x', hx, h1⟩ := option_bind_some h
        have hrx := TmRed.s1Rec_step (C := C) (b := b) (l := l) (extWhnfTm_red fuel S hx)
        split at h1
        · exact (hrx.trans .s1Rec_base).trans (extWhnfTm_red fuel S h1)
        · simp only [Tm.dsubst1Fast_eq] at h1
          exact (hrx.trans .s1Rec_loop).trans (extWhnfTm_red fuel S h1)
        · exact (hrx.trans .s1Rec_fhcom).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrx
    | _ + 1, .merid a r =>
        cases r with
        | zero => simp only [extWhnfTm, Option.some.injEq] at h; subst h; exact .merid_zero
        | one => simp only [extWhnfTm, Option.some.injEq] at h; subst h; exact .merid_one
        | var _ => simp only [extWhnfTm, Option.some.injEq] at h; subst h; exact .refl
    | fuel + 1, .suspRec C nTerm sTerm m x =>
        simp only [extWhnfTm] at h
        obtain ⟨x', hx, h1⟩ := option_bind_some h
        have hrx := TmRed.suspRec_step (C := C) (nTerm := nTerm) (sTerm := sTerm) (m := m) (extWhnfTm_red fuel S hx)
        split at h1
        · exact (hrx.trans .suspRec_north).trans (extWhnfTm_red fuel S h1)
        · exact (hrx.trans .suspRec_south).trans (extWhnfTm_red fuel S h1)
        · simp only [Tm.tsubst1Fast_eq, Tm.dsubst1Fast_eq] at h1
          exact (hrx.trans .suspRec_merid).trans (extWhnfTm_red fuel S h1)
        · exact (hrx.trans .suspRec_fhcom).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrx
    | fuel + 1, .coeSusp A r r' b =>
        simp only [extWhnfTm] at h
        by_cases hrr : r = r'
        · subst hrr
          simp only [↓reduceIte] at h
          exact TmRed.coeSusp_refl.trans (extWhnfTm_red fuel S h)
        · simp only [hrr, ↓reduceIte] at h
          obtain ⟨b', hb, h1⟩ := option_bind_some h
          have hrb := TmRed.coeSusp_step (A := A) (r := r) (r' := r') (extWhnfTm_red fuel S hb)
          split at h1
          · cases h1; exact hrb.trans .coeSusp_north
          · cases h1; exact hrb.trans .coeSusp_south
          · exact (hrb.trans .coeSusp_merid).trans (extWhnfTm_red fuel S h1)
          · exact (hrb.trans .coeSusp_fhcom).trans (extWhnfTm_red fuel S h1)
          · cases h1; exact hrb
    | fuel + 1, .squash x y r =>
        cases r with
        | zero =>
            simp only [extWhnfTm] at h
            exact TmRed.squash_zero.trans (extWhnfTm_red fuel S h)
        | one =>
            simp only [extWhnfTm] at h
            exact TmRed.squash_one.trans (extWhnfTm_red fuel S h)
        | var _ => simp only [extWhnfTm, Option.some.injEq] at h; subst h; exact .refl
    | fuel + 1, .truncRec C f sq x =>
        simp only [extWhnfTm] at h
        obtain ⟨x', hx, h1⟩ := option_bind_some h
        have hrx := TmRed.truncRec_step (C := C) (f := f) (sq := sq) (extWhnfTm_red fuel S hx)
        split at h1
        · simp only [Tm.tsubst1Fast_eq] at h1
          exact (hrx.trans .truncRec_inTrunc).trans (extWhnfTm_red fuel S h1)
        · exact (hrx.trans .truncRec_squash).trans (extWhnfTm_red fuel S h1)
        · exact (hrx.trans .truncRec_fhcom).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrx
    | fuel + 1, .coeTrunc A r r' b =>
        simp only [extWhnfTm] at h
        by_cases hrr : r = r'
        · subst hrr
          simp only [↓reduceIte] at h
          exact TmRed.coeTrunc_refl.trans (extWhnfTm_red fuel S h)
        · simp only [hrr, ↓reduceIte] at h
          obtain ⟨b', hb, h1⟩ := option_bind_some h
          have hrb := TmRed.coeTrunc_step (A := A) (r := r) (r' := r') (extWhnfTm_red fuel S hb)
          split at h1
          · cases h1; exact hrb.trans .coeTrunc_inTrunc
          · exact (hrb.trans .coeTrunc_squash).trans (extWhnfTm_red fuel S h1)
          · exact (hrb.trans .coeTrunc_fhcom).trans (extWhnfTm_red fuel S h1)
          · cases h1; exact hrb
    | fuel + 1, .idRec A a0 C dTerm e =>
        simp only [extWhnfTm] at h
        obtain ⟨e', he, h1⟩ := option_bind_some h
        have hre := TmRed.idRec_step (A := A) (a0 := a0) (C := C) (dTerm := dTerm) (extWhnfTm_red fuel S he)
        split at h1
        · exact (hre.trans .idRec_idIn).trans (extWhnfTm_red fuel S h1)
        · exact (hre.trans .idRec_fhcom).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hre
    | fuel + 1, .coeId A a0 a1 r r' b =>
        simp only [extWhnfTm] at h
        by_cases hrr : r = r'
        · subst hrr
          simp only [↓reduceIte] at h
          exact TmRed.coeId_refl.trans (extWhnfTm_red fuel S h)
        · simp only [hrr, ↓reduceIte] at h
          obtain ⟨b', hb, h1⟩ := option_bind_some h
          have hrb := TmRed.coeId_step (A := A) (a0 := a0) (a1 := a1) (r := r) (r' := r') (extWhnfTm_red fuel S hb)
          split at h1
          · exact (hrb.trans .coeId_idIn).trans (extWhnfTm_red fuel S h1)
          · exact (hrb.trans .coeId_fhcom).trans (extWhnfTm_red fuel S h1)
          · cases h1; exact hrb
    | fuel + 1, .quotEq a0 a1 rel r =>
        cases r with
        | zero =>
            simp only [extWhnfTm] at h
            exact TmRed.quotEq_zero.trans (extWhnfTm_red fuel S h)
        | one =>
            simp only [extWhnfTm] at h
            exact TmRed.quotEq_one.trans (extWhnfTm_red fuel S h)
        | var _ => simp only [extWhnfTm, Option.some.injEq] at h; subst h; exact .refl
    | fuel + 1, .quotTrunc x y p q r s =>
        cases r with
        | zero =>
            simp only [extWhnfTm] at h
            exact TmRed.quotTrunc_r0.trans (extWhnfTm_red fuel S h)
        | one =>
            simp only [extWhnfTm] at h
            exact TmRed.quotTrunc_r1.trans (extWhnfTm_red fuel S h)
        | var _ =>
            cases s with
            | zero =>
                simp only [extWhnfTm] at h
                exact TmRed.quotTrunc_s0.trans (extWhnfTm_red fuel S h)
            | one =>
                simp only [extWhnfTm] at h
                exact TmRed.quotTrunc_s1.trans (extWhnfTm_red fuel S h)
            | var _ => simp only [extWhnfTm, Option.some.injEq] at h; subst h; exact .refl
    | fuel + 1, .quotRec C f eq tr x =>
        simp only [extWhnfTm] at h
        obtain ⟨x', hx, h1⟩ := option_bind_some h
        have hrx := TmRed.quotRec_step (C := C) (f := f) (eq := eq) (tr := tr) (extWhnfTm_red fuel S hx)
        split at h1
        · simp only [Tm.tsubst1Fast_eq] at h1
          exact (hrx.trans .quotRec_quotIn).trans (extWhnfTm_red fuel S h1)
        · exact (hrx.trans .quotRec_quotEq).trans (extWhnfTm_red fuel S h1)
        · exact (hrx.trans .quotRec_quotTrunc).trans (extWhnfTm_red fuel S h1)
        · exact (hrx.trans .quotRec_fhcom).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrx
    | fuel + 1, .coeQuot A R r r' b =>
        simp only [extWhnfTm] at h
        by_cases hrr : r = r'
        · subst hrr
          simp only [↓reduceIte] at h
          exact TmRed.coeQuot_refl.trans (extWhnfTm_red fuel S h)
        · simp only [hrr, ↓reduceIte] at h
          obtain ⟨b', hb, h1⟩ := option_bind_some h
          have hrb := TmRed.coeQuot_step (A := A) (R := R) (r := r) (r' := r') (extWhnfTm_red fuel S hb)
          split at h1
          · cases h1; exact hrb.trans .coeQuot_quotIn
          · exact (hrb.trans .coeQuot_quotEq).trans (extWhnfTm_red fuel S h1)
          · exact (hrb.trans .coeQuot_quotTrunc).trans (extWhnfTm_red fuel S h1)
          · exact (hrb.trans .coeQuot_fhcom).trans (extWhnfTm_red fuel S h1)
          · cases h1; exact hrb
    | fuel + 1, .glueP f g c r =>
        simp only [extWhnfTm] at h
        cases r with
        | zero => exact TmRed.glueP_zero.trans (extWhnfTm_red fuel S h)
        | one => exact TmRed.glueP_one.trans (extWhnfTm_red fuel S h)
        | var i => cases h; exact .refl
    | fuel + 1, .pushoutRec M fl fr fg x =>
        simp only [extWhnfTm] at h
        obtain ⟨x', hx, h1⟩ := option_bind_some h
        have hrx := TmRed.pushoutRec_step (M := M) (fl := fl) (fr := fr) (fg := fg) (extWhnfTm_red fuel S hx)
        split at h1
        · simp only [Tm.tsubst1Fast_eq] at h1
          exact (hrx.trans .pushoutRec_inlP).trans (extWhnfTm_red fuel S h1)
        · simp only [Tm.tsubst1Fast_eq] at h1
          exact (hrx.trans .pushoutRec_inrP).trans (extWhnfTm_red fuel S h1)
        · simp only [Tm.tsubst1Fast_eq, Tm.dsubst1Fast_eq] at h1
          exact (hrx.trans .pushoutRec_glueP).trans (extWhnfTm_red fuel S h1)
        · exact (hrx.trans .pushoutRec_fhcom).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hrx
    | fuel + 1, .coePushout A B C f g r r' b =>
        simp only [extWhnfTm] at h
        by_cases hrr : r = r'
        · subst hrr
          simp only [↓reduceIte] at h
          exact TmRed.coePushout_refl.trans (extWhnfTm_red fuel S h)
        · simp only [hrr, ↓reduceIte] at h
          obtain ⟨b', hb, h1⟩ := option_bind_some h
          have hrb := TmRed.coePushout_step (A := A) (B := B) (C := C) (f := f) (g := g)
            (r := r) (r' := r') (extWhnfTm_red fuel S hb)
          split at h1
          · cases h1; exact hrb.trans .coePushout_inlP
          · cases h1; exact hrb.trans .coePushout_inrP
          · exact (hrb.trans .coePushout_glueP).trans (extWhnfTm_red fuel S h1)
          · exact (hrb.trans .coePushout_fhcom).trans (extWhnfTm_red fuel S h1)
          · cases h1; exact hrb
    | _ + 1, .coeHit (.leaf _) _ _ _ | _ + 1, .coeHit (.unOp .list _) _ _ _
    | _ + 1, .coeHit (.sum _ _) _ _ _ | _ + 1, .coeHit (.binder _ _ _) _ _ _
    | _ + 1, .coeHit (.pathP _ _ _) _ _ _ | _ + 1, .coeHit (.el _) _ _ _
    | _ + 1, .coeHit (.glue _ _ _ _) _ _ _ =>
        cases h; exact .refl
    | fuel + 1, .split φ u1 ψ u2 =>
        simp only [extWhnfTm] at h
        cases hφ : extCofSatBool DSub.id φ with
        | true =>
            simp only [hφ, ↓reduceIte] at h
            exact (TmRed.split_l hφ).trans (extWhnfTm_red fuel S h)
        | false =>
            simp only [hφ, Bool.false_eq_true, ↓reduceIte] at h
            cases hψ : extCofSatBool DSub.id ψ with
            | true =>
                simp only [hψ, ↓reduceIte] at h
                exact (TmRed.split_r hψ).trans (extWhnfTm_red fuel S h)
            | false =>
                simp only [hψ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                subst h; exact .refl
    | fuel + 1, .lift a =>
        simp only [extWhnfTm] at h
        obtain ⟨a', ha, h1⟩ := option_bind_some h
        have hra := TmRed.lift_step (extWhnfTm_red fuel S ha)
        split at h1
        · cases h1; exact hra.trans .lift_cEmpty
        · cases h1; exact hra.trans .lift_cUnit
        · cases h1; exact hra.trans .lift_cBool
        · cases h1; exact hra.trans .lift_cNat
        · cases h1; exact hra.trans .lift_cU
        · cases h1; exact hra.trans .lift_cSum
        · cases h1; exact hra.trans .lift_cPi
        · cases h1; exact hra.trans .lift_cSigma
        · cases h1; exact hra.trans .lift_cPathP
        · exact (hra.trans .lift_cGlue).trans (extWhnfTm_red fuel S h1)
        · cases h1; exact hra.trans .lift_cList
        · cases h1; exact hra.trans .lift_cS1
        · cases h1; exact hra.trans .lift_cSusp
        · cases h1; exact hra.trans .lift_cTrunc
        · cases h1; exact hra.trans .lift_cId
        · cases h1; exact hra.trans .lift_cQuot
        · cases h1; exact hra.trans .lift_cPushout
        · cases h1; exact hra
    | fuel + 1, .cGlue φ u e b =>
        simp only [extWhnfTm] at h
        cases hφ : extCofSatBool DSub.id φ with
        | true =>
            simp only [hφ, ↓reduceIte] at h
            exact (TmRed.cGlue_face hφ).trans (extWhnfTm_red fuel S h)
        | false =>
            simp only [hφ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h; exact .refl
    | fuel + 1, .glueTm φ T e B u a =>
        simp only [extWhnfTm] at h
        cases hφ : extCofSatBool DSub.id φ with
        | true =>
            simp only [hφ, ↓reduceIte] at h
            exact (TmRed.glueTm_face hφ).trans (extWhnfTm_red fuel S h)
        | false =>
            simp only [hφ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h; exact .refl
    | fuel + 1, .unglue φ e B g =>
        simp only [extWhnfTm] at h
        cases hφ : extCofSatBool DSub.id φ with
        | true =>
            simp only [hφ, ↓reduceIte] at h
            exact (TmRed.unglue_face hφ).trans (extWhnfTm_red fuel S h)
        | false =>
            simp only [hφ, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨g', hg, h1⟩ := option_bind_some h
            have hrg := TmRed.unglue_step (φ := φ) (e := e) (B := B) (extWhnfTm_red fuel S hg)
            split at h1
            · rename_i φ' T' e' B' u' a'
              by_cases hmatch : (φ' = φ && e' = e && B' = B) = true
              · simp only [hmatch, ↓reduceIte] at h1
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
                exact (hrg.trans .unglue_beta).trans (extWhnfTm_red fuel S h1)
              · have hmf : (decide (φ' = φ) && decide (e' = e) && decide (B' = B)) = false :=
                  Bool.eq_false_iff.mpr hmatch
                simp only [hmf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1
                subst h1; exact hrg
            · cases h1; exact hrg
    | fuel + 1, .com A r r' φ u b =>
        simp only [extWhnfTm] at h
        by_cases hrr : r = r'
        · subst hrr
          simp only [↓reduceIte] at h
          exact TmRed.com_refl.trans (extWhnfTm_red fuel S h)
        · simp only [hrr, ↓reduceIte] at h
          cases hφ : extCofSatBool DSub.id φ with
          | true =>
              simp only [hφ, ↓reduceIte, Tm.dsubst1Fast_eq] at h
              exact (TmRed.com_face hφ).trans (extWhnfTm_red fuel S h)
          | false =>
              simp only [hφ, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨A', hA, h1⟩ := option_bind_some h
              have hrA := TmRed.com_ty_step (r := r) (r' := r') (φ := φ) (t := u) (b := b)
                (extWhnfTy_red fuel S hA)
              split at h1
              · exact (hrA.trans .com_u).trans (extWhnfTm_red fuel S h1)
              · exact (hrA.trans .com_glue).trans (extWhnfTm_red fuel S h1)
              · exact (hrA.trans .com_pi).trans (extWhnfTm_red fuel S h1)
              · exact (hrA.trans .com_sigma).trans (extWhnfTm_red fuel S h1)
              · exact (hrA.trans .com_s1).trans (extWhnfTm_red fuel S h1)
              · exact (hrA.trans .com_susp).trans (extWhnfTm_red fuel S h1)
              · exact (hrA.trans .com_trunc).trans (extWhnfTm_red fuel S h1)
              · exact (hrA.trans .com_id).trans (extWhnfTm_red fuel S h1)
              · exact (hrA.trans .com_quot).trans (extWhnfTm_red fuel S h1)
              · exact (hrA.trans .com_pushout).trans (extWhnfTm_red fuel S h1)
              · cases h1; exact hrA
    | fuel + 1, .fhcom A r r' φ u b =>
        simp only [extWhnfTm] at h
        by_cases hrr : r = r'
        · subst hrr
          simp only [↓reduceIte] at h
          exact TmRed.fhcom_refl.trans (extWhnfTm_red fuel S h)
        · simp only [hrr, ↓reduceIte] at h
          cases hφ : extCofSatBool DSub.id φ with
          | true =>
              simp only [hφ, ↓reduceIte, Tm.dsubst1Fast_eq] at h
              exact (TmRed.fhcom_face hφ).trans (extWhnfTm_red fuel S h)
          | false =>
              simp only [hφ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h; exact .refl
    | _ + 1, .leaf k => cases k <;> (cases h; exact .refl)
    | _ + 1, .cBinder op _ _ => cases op <;> (cases h; exact .refl)
    | _ + 1, .var _ | _ + 1, .emptyRec _ _
    | _ + 1, .succ _ | _ + 1, .inl _ | _ + 1, .inr _ | _ + 1, .lam _ _ | _ + 1, .pair _ _
    | _ + 1, .plam _ | _ + 1, .cSum _ _ | _ + 1, .cPathP _ _ _
    | _ + 1, .cons _ _ | _ + 1, .cList _ | _ + 1, .cSusp _ | _ + 1, .inTrunc _ | _ + 1, .cTrunc _
    | _ + 1, .idIn _ _ | _ + 1, .cId _ _ _ | _ + 1, .quotIn _ | _ + 1, .cQuot _ _
    | _ + 1, .inlP _ | _ + 1, .inrP _ | _ + 1, .cPushout _ _ _ _ _ =>
        cases h; exact .refl
end

/-- Recursive open type normalizer decoding `El` / `Glue` through `Sum`/`Π`/`Σ`/`List`
    while leaving erased `PathP` bodies untouched. -/
private def extNormTyAux : Nat → Sig → {d n : Nat} → Ty d n → Option (Ty d n)
  | 0, _, _, _, _ => none
  | fuel + 1, S, _, _, A =>
      if A.isF2Skeleton then some A
      else
        (extWhnfTy (fuel + 1) S A).bind fun A' =>
          match A' with
          | .sum A1 A2 => do
              let B1 ← extNormTyAux fuel S A1
              let B2 ← extNormTyAux fuel S A2
              some (.sum B1 B2)
          | .pi A1 A2 => do
              let B1 ← extNormTyAux fuel S A1
              let B2 ← extNormTyAux fuel S A2
              some (.pi B1 B2)
          | .sigma A1 A2 => do
              let B1 ← extNormTyAux fuel S A1
              let B2 ← extNormTyAux fuel S A2
              some (.sigma B1 B2)
          | .list A1 => do
              let B1 ← extNormTyAux fuel S A1
              some (.list B1)
          | _ => some A'

/-- Normalize a core type `A` into its `F2`-skeleton / weak-head normal form.
    Guaranteed identity (`some A`) on any type with `A.isF2Skeleton = true`. -/
def extNormTy (fuel : Nat) (S : Sig) {d n : Nat} (A : Ty d n) : Option (Ty d n) :=
  if A.isF2Skeleton then some A else extNormTyAux fuel S A

theorem extNormTy_id_of_f2 (fuel : Nat) (S : Sig) {d n : Nat} {A : Ty d n}
    (hf2 : A.isF2Skeleton = true) : extNormTy fuel S A = some A := by
  simp [extNormTy, hf2]

private theorem extNormTyAux_succ_eq (fuel : Nat) (S : Sig) {d n : Nat} (A : Ty d n) :
    extNormTyAux (fuel + 1) S A = extNormTy (fuel + 1) S A := by
  unfold extNormTy
  cases hf2 : A.isF2Skeleton with
  | true => simp [extNormTyAux, hf2]
  | false => rfl

/-- Unfolding of `extNormTy (fuel + 1)` when `extWhnfTy` reaches an atomic `F2` type. -/
theorem extNormTy_succ_atom (fuel : Nat) (S : Sig) {d n : Nat} {A B : Ty d n}
    (hf2 : A.isF2Skeleton = false)
    (hwh : extWhnfTy (fuel + 1) S A = some B)
    (hAtom : B = .empty ∨ B = .unit ∨ B = .bool ∨ B = .nat ∨
      (∃ P a0 a1, B = .pathP P a0 a1) ∨ (∃ T a0 a1, B = .id T a0 a1)) :
    extNormTy (fuel + 1) S A = some B := by
  simp only [extNormTy, hf2, Bool.false_eq_true, ↓reduceIte, extNormTyAux, hwh, Option.bind]
  rcases hAtom with rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

/-- Unfolding of `extNormTy (fuel + 2)` on a non-`F2`-skeleton type into `extWhnfTy`
    followed by recursive `extNormTy (fuel + 1)` on compound type formers. -/
theorem extNormTy_succ_of_false (fuel : Nat) (S : Sig) {d n : Nat} {A : Ty d n}
    (hf2 : A.isF2Skeleton = false) :
    extNormTy (fuel + 2) S A =
      (extWhnfTy (fuel + 2) S A).bind fun A' =>
        match A' with
        | .sum A1 A2 => (extNormTy (fuel + 1) S A1).bind fun B1 =>
            (extNormTy (fuel + 1) S A2).bind fun B2 => some (.sum B1 B2)
        | .pi A1 A2 => (extNormTy (fuel + 1) S A1).bind fun B1 =>
            (extNormTy (fuel + 1) S A2).bind fun B2 => some (.pi B1 B2)
        | .sigma A1 A2 => (extNormTy (fuel + 1) S A1).bind fun B1 =>
            (extNormTy (fuel + 1) S A2).bind fun B2 => some (.sigma B1 B2)
        | .list A1 => (extNormTy (fuel + 1) S A1).bind fun B1 => some (.list B1)
        | _ => some A' := by
  conv => lhs; unfold extNormTy; simp only [hf2, Bool.false_eq_true, ↓reduceIte]; unfold extNormTyAux; simp only [hf2, Bool.false_eq_true, ↓reduceIte]
  cases extWhnfTy (fuel + 2) S A with
  | none => rfl
  | some A' =>
      cases A' with
      | sum A1 A2 => simp only [Option.bind, bind, extNormTyAux_succ_eq]
      | binder op A1 A2 =>
          cases op <;> simp only [Option.bind, bind, extNormTyAux_succ_eq]
      | unOp op A1 =>
          cases op with
          | list => simp only [Option.bind, bind, extNormTyAux_succ_eq]
          | susp | trunc => rfl
      | _ => rfl


private theorem extNormTyAux_red :
    ∀ (fuel : Nat) (S : Sig) {d n : Nat} {A A' : Ty d n},
      extNormTyAux fuel S A = some A' → TyRed S A A'
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, S, _, _, A, A', h => by
      simp only [extNormTyAux] at h
      by_cases hf2 : A.isF2Skeleton = true
      · simp only [hf2, ↓reduceIte, Option.some.injEq] at h
        subst h; exact .refl
      · simp only [hf2] at h
        obtain ⟨Amid, hwh, h1⟩ := option_bind_some h
        have hr1 := extWhnfTy_red (fuel + 1) S hwh
        split at h1
        · obtain ⟨B1, hB1, h2⟩ := option_bind_some h1
          obtain ⟨B2, hB2, h3⟩ := option_bind_some h2
          cases h3
          exact hr1.trans (.sum (extNormTyAux_red fuel S hB1) (extNormTyAux_red fuel S hB2))
        · obtain ⟨B1, hB1, h2⟩ := option_bind_some h1
          obtain ⟨B2, hB2, h3⟩ := option_bind_some h2
          cases h3
          exact hr1.trans (.pi (extNormTyAux_red fuel S hB1) (extNormTyAux_red fuel S hB2))
        · obtain ⟨B1, hB1, h2⟩ := option_bind_some h1
          obtain ⟨B2, hB2, h3⟩ := option_bind_some h2
          cases h3
          exact hr1.trans (.sigma (extNormTyAux_red fuel S hB1) (extNormTyAux_red fuel S hB2))
        · obtain ⟨B1, hB1, h2⟩ := option_bind_some h1
          cases h2
          exact hr1.trans (.list (extNormTyAux_red fuel S hB1))
        · cases h1; exact hr1

theorem extNormTy_red (fuel : Nat) (S : Sig) {d n : Nat} {A A' : Ty d n}
    (h : extNormTy fuel S A = some A') : TyRed S A A' := by
  unfold extNormTy at h
  by_cases hf2 : A.isF2Skeleton = true
  · simp only [hf2, ↓reduceIte, Option.some.injEq] at h
    subst h; exact .refl
  · simp only [hf2] at h
    exact extNormTyAux_red fuel S h

end Feijoa.Extract
