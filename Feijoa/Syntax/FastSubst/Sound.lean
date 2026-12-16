import Feijoa.Syntax.SubstLaws
import Feijoa.Syntax.FastSubst.Defs

namespace Feijoa.Syntax

/-! ## 1. Reference Cutoff-Shift Specs (`DSub.shiftAt`, `TRen.shiftAt`) -/

/-- Reference dimension shift: keeps indices `< dcut` and adds `ddelta` to indices `≥ dcut`. -/
def DSub.shiftAt {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') : DSub d' d :=
  fun i =>
    if h : i.val < dcut then .var ⟨i.val, by omega⟩
    else .var ⟨i.val + ddelta, by omega⟩

/-- Reference term renaming shift: keeps indices `< tcut` and adds `tdelta` to indices `≥ tcut`. -/
def TRen.shiftAt {n n' : Nat} (tcut tdelta : Nat) (hn : n + tdelta ≤ n') : TRen n' n :=
  fun x =>
    if h : x.val < tcut then ⟨x.val, by omega⟩
    else ⟨x.val + tdelta, by omega⟩

theorem DSub.shiftAt_lift {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') :
    DSub.lift (DSub.shiftAt dcut ddelta hd) =
      DSub.shiftAt (d := d + 1) (d' := d' + 1) (dcut + 1) ddelta (by omega) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [DSub.lift, Fin.cases_zero, DSub.shiftAt, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
    rfl
  · simp only [DSub.lift, Fin.cases_succ, DSub.shiftAt, Fin.val_succ]
    by_cases h : j.val < dcut
    · have h' : j.val + 1 < dcut + 1 := by omega
      simp only [h, h', ↓reduceDIte, Dim.subst, DSub.shift, Fin.succ]
    · have h' : ¬ (j.val + 1 < dcut + 1) := by omega
      simp only [h, h', ↓reduceDIte, Dim.subst, DSub.shift, Fin.succ]
      congr 1; apply Fin.ext; dsimp only; omega

theorem TRen.shiftAt_lift {n n' : Nat} (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    TRen.lift (TRen.shiftAt tcut tdelta hn) =
      TRen.shiftAt (n := n + 1) (n' := n' + 1) (tcut + 1) tdelta (by omega) := by
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TRen.lift, Fin.cases_zero, TRen.shiftAt, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
    rfl
  · simp only [TRen.lift, Fin.cases_succ, TRen.shiftAt, Fin.val_succ]
    by_cases h : j.val < tcut
    · have h' : j.val + 1 < tcut + 1 := by omega
      simp only [h, h', ↓reduceDIte, Fin.succ]
    · have h' : ¬ (j.val + 1 < tcut + 1) := by omega
      simp only [h, h', ↓reduceDIte, Fin.succ]
      apply Fin.ext; dsimp only; omega

theorem TRen.shiftAt_lift2 {n n' : Nat} (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    TRen.lift2 (TRen.shiftAt tcut tdelta hn) =
      TRen.shiftAt (n := n + 2) (n' := n' + 2) (tcut + 2) tdelta (by omega) := by
  simp only [TRen.lift2, TRen.shiftAt_lift]

theorem TRen.shiftAt_lift3 {n n' : Nat} (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    TRen.lift3 (TRen.shiftAt tcut tdelta hn) =
      TRen.shiftAt (n := n + 3) (n' := n' + 3) (tcut + 3) tdelta (by omega) := by
  simp only [TRen.lift3, TRen.shiftAt_lift2, TRen.shiftAt_lift]

theorem DSub.shiftAt_zero_zero {d : Nat} :
    DSub.shiftAt (d := d) (d' := d) 0 0 (Nat.le_refl _) = DSub.id := by
  funext i
  simp only [DSub.shiftAt, Nat.not_lt_zero, ↓reduceDIte, Nat.add_zero, DSub.id]

theorem DSub.shiftAt_zero_one {d : Nat} :
    DSub.shiftAt (d := d) (d' := d + 1) 0 1 (Nat.le_refl _) = DSub.shift := by
  funext i
  simp only [DSub.shiftAt, Nat.not_lt_zero, ↓reduceDIte, DSub.shift, Fin.succ]

theorem DSub.shiftAt_closed {d' : Nat} :
    DSub.shiftAt (d := 0) (d' := d') 0 0 (Nat.zero_le _) = DSub.closed := by
  funext i; exact Fin.elim0 i

theorem TRen.shiftAt_zero_zero {n : Nat} :
    TRen.shiftAt (n := n) (n' := n) 0 0 (Nat.le_refl _) = TRen.id := by
  funext x
  simp only [TRen.shiftAt, Nat.not_lt_zero, ↓reduceDIte, Nat.add_zero, TRen.id]

theorem TRen.shiftAt_zero_one {n : Nat} :
    TRen.shiftAt (n := n) (n' := n + 1) 0 1 (Nat.le_refl _) = TRen.shift := by
  funext x
  simp only [TRen.shiftAt, Nat.not_lt_zero, ↓reduceDIte, TRen.shift, Fin.succ]

theorem TRen.shiftAt_closed {n' : Nat} :
    TRen.shiftAt (n := 0) (n' := n') 0 0 (Nat.zero_le _) = TRen.closed := by
  funext x; exact Fin.elim0 x

theorem TRen.shiftAt_listMotive {n : Nat} :
    TRen.shiftAt (n := n + 1) (n' := n + 2) 1 1 (Nat.le_refl _) = TRen.listMotive := by
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TRen.shiftAt, Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte, TRen.listMotive, Fin.cases_zero]
    rfl
  · simp only [TRen.shiftAt, Fin.val_succ, TRen.listMotive, Fin.cases_succ]
    have h : ¬ (j.val + 1 < 1) := by omega
    simp only [h, ↓reduceDIte, Fin.succ]

theorem TRen.comp_shift_shiftAt0 {n n' : Nat} (k : Nat) (hk : n + 1 + k ≤ n') :
    TRen.comp (TRen.shiftAt (n := n + 1) (n' := n') 0 k hk) TRen.shift =
      TRen.shiftAt (n := n) (n' := n') 0 (k + 1) (by omega) := by
  funext x
  simp only [TRen.comp, TRen.shift, TRen.shiftAt, Nat.not_lt_zero, ↓reduceDIte, Fin.val_succ]
  apply Fin.ext; dsimp only; omega

theorem DSub.comp_shift_shiftAt0 {d d' : Nat} (k : Nat) (hk : d + k ≤ d') :
    DSub.comp DSub.shift (DSub.shiftAt (d := d) (d' := d') 0 k hk) =
      DSub.shiftAt (d := d) (d' := d' + 1) 0 (k + 1) (by omega) := by
  funext i
  simp only [DSub.comp, DSub.shift, DSub.shiftAt, Nat.not_lt_zero, ↓reduceDIte, Dim.subst, Fin.succ]
  rfl

theorem TRen.comp_shift_shiftAt0_left {n n' : Nat} (k : Nat) (hk : n + k ≤ n') :
    TRen.comp TRen.shift (TRen.shiftAt (n := n) (n' := n') 0 k hk) =
      TRen.shiftAt (n := n) (n' := n' + 1) 0 (k + 1) (by omega) := by
  funext x
  simp only [TRen.comp, TRen.shift, TRen.shiftAt, Nat.not_lt_zero, ↓reduceDIte, Fin.succ]
  rfl

theorem Dim.dshiftAt_eq {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') :
    (r : Dim d) → r.dshiftAt dcut ddelta hd = r.subst (DSub.shiftAt dcut ddelta hd)
  | .zero => rfl
  | .one => rfl
  | .var _ => rfl

theorem Cof.dshiftAt_ceq {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {r s} :
    Cof.dshiftAt (d := d) dcut ddelta hd (.ceq r s) =
      .ceq (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd) := rfl

theorem Cof.dshiftAt_cor {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {a b} :
    Cof.dshiftAt (d := d) dcut ddelta hd (.cor a b) =
      .cor (a.dshiftAt dcut ddelta hd) (b.dshiftAt dcut ddelta hd) := rfl

theorem Cof.dshiftAt_cand {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {a b} :
    Cof.dshiftAt (d := d) dcut ddelta hd (.cand a b) =
      .cand (a.dshiftAt dcut ddelta hd) (b.dshiftAt dcut ddelta hd) := rfl

theorem Cof.dshiftAt_call {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {a} :
    Cof.dshiftAt (d := d) dcut ddelta hd (.call a) = .call (a.dshiftAt (dcut + 1) ddelta (by omega)) :=
  rfl

theorem Cof.dshiftAt_eq {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') :
    (φ : Cof d) → φ.dshiftAt dcut ddelta hd = φ.dsubst (DSub.shiftAt dcut ddelta hd)
  | .ceq r s => by simp only [Cof.dshiftAt_ceq, Cof.dsubst, Dim.dshiftAt_eq]
  | .cor a b => by simp only [Cof.dshiftAt_cor, Cof.dsubst, a.dshiftAt_eq, b.dshiftAt_eq]
  | .cand a b => by simp only [Cof.dshiftAt_cand, Cof.dsubst, a.dshiftAt_eq, b.dshiftAt_eq]
  | .call a => by
      simp only [Cof.dshiftAt_call, Cof.dsubst, DSub.shiftAt_lift]
      exact congrArg Cof.call (a.dshiftAt_eq (dcut + 1) ddelta (by omega))

/-! The defining equations of the plain shift, one per case, hold by `rfl` for the `Id`
    instance; proofs unfold `shiftDT` through them. -/

theorem Ty.shiftDT_empty {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.empty) =
      .empty := rfl

theorem Ty.shiftDT_unit {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.unit) =
      .unit := rfl

theorem Ty.shiftDT_bool {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.bool) =
      .bool := rfl

theorem Ty.shiftDT_nat {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.nat) =
      .nat := rfl

theorem Ty.shiftDT_sum {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.sum A B) =
      .sum (A.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_pi {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.pi A B) =
      .pi (A.shiftDT dcut ddelta hd tcut tdelta hn)
        (B.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) := rfl

theorem Ty.shiftDT_sigma {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.sigma A B) =
      .sigma (A.shiftDT dcut ddelta hd tcut tdelta hn)
        (B.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) := rfl

theorem Ty.shiftDT_pathP {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A a0 a1} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.pathP A a0 a1) =
      .pathP (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
        (a0.shiftDT dcut ddelta hd tcut tdelta hn)
        (a1.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_u {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.u l) =
      .u l := rfl

theorem Ty.shiftDT_el {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.el a) =
      .el (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_glue {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ T e B} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.glue φ T e B) =
      .glue (φ.dshiftAt dcut ddelta hd)
        (T.shiftDT dcut ddelta hd tcut tdelta hn)
        (e.shiftDT dcut ddelta hd tcut tdelta hn)
        (B.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_list {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.list A) =
      .list (A.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_s1 {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.s1) =
      .s1 := rfl

theorem Ty.shiftDT_susp {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.susp A) =
      .susp (A.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_trunc {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.trunc A) =
      .trunc (A.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_id {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A a0 a1} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.id A a0 a1) =
      .id (A.shiftDT dcut ddelta hd tcut tdelta hn)
        (a0.shiftDT dcut ddelta hd tcut tdelta hn)
        (a1.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_quot {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A R} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.quot A R) =
      .quot (A.shiftDT dcut ddelta hd tcut tdelta hn)
        (R.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega)) := rfl

theorem Ty.shiftDT_pushout {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B C f g} :
    Ty.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.pushout A B C f g) =
      .pushout (A.shiftDT dcut ddelta hd tcut tdelta hn)
        (B.shiftDT dcut ddelta hd tcut tdelta hn)
        (C.shiftDT dcut ddelta hd tcut tdelta hn)
        (f.shiftDT dcut ddelta hd tcut tdelta hn)
        (g.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_var {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {x} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.var x) =
      if _h : x.val < tcut then .var ⟨x.val, by omega⟩
      else .var ⟨x.val + tdelta, by omega⟩ := rfl

theorem Tm.shiftDT_const {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {c ls} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.const c ls) =
      .const c ls := rfl

theorem Tm.shiftDT_emptyRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C t} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.emptyRec C t) =
      .emptyRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_tt {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.tt) =
      .tt := rfl

theorem Tm.shiftDT_true {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.true) =
      .true := rfl

theorem Tm.shiftDT_false {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.false) =
      .false := rfl

theorem Tm.shiftDT_boolRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C t u0 u1} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.boolRec C t u0 u1) =
      .boolRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (t.shiftDT dcut ddelta hd tcut tdelta hn)
        (u0.shiftDT dcut ddelta hd tcut tdelta hn)
        (u1.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_zero {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.zero) =
      .zero := rfl

theorem Tm.shiftDT_natLit {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {k} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.natLit k) =
      .natLit k := rfl

theorem Tm.shiftDT_succ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.succ t) =
      .succ (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_natRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C z s t} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.natRec C z s t) =
      .natRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (z.shiftDT dcut ddelta hd tcut tdelta hn)
        (s.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega))
        (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_inl {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.inl t) =
      .inl (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_inr {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.inr t) =
      .inr (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_sumRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C u v t} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.sumRec C u v t) =
      .sumRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (u.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (v.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_lam {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A t} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.lam A t) =
      .lam (A.shiftDT dcut ddelta hd tcut tdelta hn)
        (t.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) := rfl

theorem Tm.shiftDT_app {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {f u} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.app f u) =
      .app (f.shiftDT dcut ddelta hd tcut tdelta hn)
        (u.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_pair {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t u} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.pair t u) =
      .pair (t.shiftDT dcut ddelta hd tcut tdelta hn)
        (u.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_fst {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.fst t) =
      .fst (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_snd {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.snd t) =
      .snd (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_plam {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.plam t) =
      .plam (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) := rfl

theorem Tm.shiftDT_papp {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {p r} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.papp p r) =
      .papp (p.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_abort {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.abort) =
      .abort := rfl

theorem Tm.shiftDT_split {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ t ψ u} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.split φ t ψ u) =
      .split (φ.dshiftAt dcut ddelta hd)
        (t.shiftDT dcut ddelta hd tcut tdelta hn)
        (ψ.dshiftAt dcut ddelta hd)
        (u.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_com {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A r r' φ t b} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.com A r r' φ t b) =
      .com (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
        (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd)
        (φ.dshiftAt dcut ddelta hd)
        (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
        (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_fhcom {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A r r' φ t b} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.fhcom A r r' φ t b) =
      .fhcom (A.shiftDT dcut ddelta hd tcut tdelta hn)
        (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd)
        (φ.dshiftAt dcut ddelta hd)
        (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
        (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_ann {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t A} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.ann t A) =
      .ann (t.shiftDT dcut ddelta hd tcut tdelta hn)
        (A.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cEmpty {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cEmpty l) =
      .cEmpty l := rfl

theorem Tm.shiftDT_cUnit {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cUnit l) =
      .cUnit l := rfl

theorem Tm.shiftDT_cBool {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cBool l) =
      .cBool l := rfl

theorem Tm.shiftDT_cNat {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cNat l) =
      .cNat l := rfl

theorem Tm.shiftDT_cU {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l j} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cU l j) =
      .cU l j := rfl

theorem Tm.shiftDT_cSum {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cSum a b) =
      .cSum (a.shiftDT dcut ddelta hd tcut tdelta hn)
        (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cPi {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cPi a b) =
      .cPi (a.shiftDT dcut ddelta hd tcut tdelta hn)
        (b.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) := rfl

theorem Tm.shiftDT_cSigma {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cSigma a b) =
      .cSigma (a.shiftDT dcut ddelta hd tcut tdelta hn)
        (b.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) := rfl

theorem Tm.shiftDT_cPathP {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a a0 a1} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cPathP a a0 a1) =
      .cPathP (a.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
        (a0.shiftDT dcut ddelta hd tcut tdelta hn)
        (a1.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cGlue {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ t e b} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cGlue φ t e b) =
      .cGlue (φ.dshiftAt dcut ddelta hd)
        (t.shiftDT dcut ddelta hd tcut tdelta hn)
        (e.shiftDT dcut ddelta hd tcut tdelta hn)
        (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_lift {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.lift a) =
      .lift (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_glueTm {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ T e B t a} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.glueTm φ T e B t a) =
      .glueTm (φ.dshiftAt dcut ddelta hd)
        (T.shiftDT dcut ddelta hd tcut tdelta hn)
        (e.shiftDT dcut ddelta hd tcut tdelta hn)
        (B.shiftDT dcut ddelta hd tcut tdelta hn)
        (t.shiftDT dcut ddelta hd tcut tdelta hn)
        (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_unglue {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ e B g} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.unglue φ e B g) =
      .unglue (φ.dshiftAt dcut ddelta hd)
        (e.shiftDT dcut ddelta hd tcut tdelta hn)
        (B.shiftDT dcut ddelta hd tcut tdelta hn)
        (g.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_nil {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.nil) =
      .nil := rfl

theorem Tm.shiftDT_cons {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {h t} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cons h t) =
      .cons (h.shiftDT dcut ddelta hd tcut tdelta hn)
        (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_listRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C z c xs} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.listRec C z c xs) =
      .listRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (z.shiftDT dcut ddelta hd tcut tdelta hn)
        (c.shiftDT dcut ddelta hd (tcut + 3) tdelta (by omega))
        (xs.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cList {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cList a) =
      .cList (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_base {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.base) =
      .base := rfl

theorem Tm.shiftDT_loop {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {r} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.loop r) =
      .loop (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_s1Rec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C b l x} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.s1Rec C b l x) =
      .s1Rec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (b.shiftDT dcut ddelta hd tcut tdelta hn)
        (l.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
        (x.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cS1 {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cS1 l) =
      .cS1 l := rfl

theorem Tm.shiftDT_north {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.north) =
      .north := rfl

theorem Tm.shiftDT_south {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.south) =
      .south := rfl

theorem Tm.shiftDT_merid {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a r} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.merid a r) =
      .merid (a.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_suspRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C nTerm sTerm m x} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.suspRec C nTerm sTerm m x) =
      .suspRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (nTerm.shiftDT dcut ddelta hd tcut tdelta hn)
        (sTerm.shiftDT dcut ddelta hd tcut tdelta hn)
        (m.shiftDT (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega))
        (x.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_coeHit {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A r r' b} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.coeHit A r r' b) =
      .coeHit (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
        (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd)
        (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cSusp {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cSusp a) =
      .cSusp (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_inTrunc {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.inTrunc a) =
      .inTrunc (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_squash {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {x y r} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.squash x y r) =
      .squash (x.shiftDT dcut ddelta hd tcut tdelta hn)
        (y.shiftDT dcut ddelta hd tcut tdelta hn)
        (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_truncRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C f sq x} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.truncRec C f sq x) =
      .truncRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (f.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (sq.shiftDT dcut ddelta hd tcut tdelta hn)
        (x.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cTrunc {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cTrunc a) =
      .cTrunc (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_idIn {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ p} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.idIn φ p) =
      .idIn (φ.dshiftAt dcut ddelta hd) (p.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_idRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A a0 C dTerm e} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.idRec A a0 C dTerm e) =
      .idRec (A.shiftDT dcut ddelta hd tcut tdelta hn)
        (a0.shiftDT dcut ddelta hd tcut tdelta hn)
        (C.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega))
        (dTerm.shiftDT dcut ddelta hd tcut tdelta hn)
        (e.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cId {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a a0 a1} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cId a a0 a1) =
      .cId (a.shiftDT dcut ddelta hd tcut tdelta hn)
        (a0.shiftDT dcut ddelta hd tcut tdelta hn)
        (a1.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_quotIn {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.quotIn a) =
      .quotIn (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_quotEq {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a0 a1 rel r} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.quotEq a0 a1 rel r) =
      .quotEq (a0.shiftDT dcut ddelta hd tcut tdelta hn)
        (a1.shiftDT dcut ddelta hd tcut tdelta hn)
        (rel.shiftDT dcut ddelta hd tcut tdelta hn)
        (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_quotTrunc {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {x y p q r s} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.quotTrunc x y p q r s) =
      .quotTrunc (x.shiftDT dcut ddelta hd tcut tdelta hn)
        (y.shiftDT dcut ddelta hd tcut tdelta hn)
        (p.shiftDT dcut ddelta hd tcut tdelta hn)
        (q.shiftDT dcut ddelta hd tcut tdelta hn)
        (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_quotRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C f eq tr x} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.quotRec C f eq tr x) =
      .quotRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (f.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (eq.shiftDT dcut ddelta hd tcut tdelta hn)
        (tr.shiftDT dcut ddelta hd tcut tdelta hn)
        (x.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cQuot {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a r} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cQuot a r) =
      .cQuot (a.shiftDT dcut ddelta hd tcut tdelta hn)
        (r.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega)) := rfl

theorem Tm.shiftDT_inlP {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.inlP a) =
      .inlP (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_inrP {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {b} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.inrP b) =
      .inrP (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_glueP {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {f g c r} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.glueP f g c r) =
      .glueP (f.shiftDT dcut ddelta hd tcut tdelta hn)
        (g.shiftDT dcut ddelta hd tcut tdelta hn)
        (c.shiftDT dcut ddelta hd tcut tdelta hn)
        (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_pushoutRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {M fl fr fg x} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.pushoutRec M fl fr fg x) =
      .pushoutRec (M.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (fl.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (fr.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
        (fg.shiftDT (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega))
        (x.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cPushout {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b c f g} :
    Tm.shiftDT (d := d) (n := n) dcut ddelta hd tcut tdelta hn (.cPushout a b c f g) =
      .cPushout (a.shiftDT dcut ddelta hd tcut tdelta hn)
        (b.shiftDT dcut ddelta hd tcut tdelta hn)
        (c.shiftDT dcut ddelta hd tcut tdelta hn)
        (f.shiftDT dcut ddelta hd tcut tdelta hn)
        (g.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

private theorem le_addk {a b c : Nat} (k : Nat) (h : a + b ≤ c) : a + k + b ≤ c + k := by omega

set_option maxHeartbeats 400000 in
mutual
  theorem Ty.shiftDT_eq {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
      (A : Ty d n) →
        A.shiftDT dcut ddelta hd tcut tdelta hn =
          (A.dsubst (DSub.shiftAt dcut ddelta hd)).tren (TRen.shiftAt tcut tdelta hn)
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by
        dsimp only [Ty.shiftDT_sum, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn, B.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .pi A B => by
        dsimp only [Ty.shiftDT_pi, Ty.dsubst, Ty.tren]
        rw [TRen.shiftAt_lift, A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          B.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn)]
    | .sigma A B => by
        dsimp only [Ty.shiftDT_sigma, Ty.dsubst, Ty.tren]
        rw [TRen.shiftAt_lift, A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          B.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn)]
    | .pathP A a0 a1 => by
        dsimp only [Ty.shiftDT_pathP, Ty.dsubst, Ty.tren]
        rw [DSub.shiftAt_lift, A.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          a0.shiftDT_eq dcut ddelta hd tcut tdelta hn, a1.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .u _ => rfl
    | .el a => by
        dsimp only [Ty.shiftDT_el, Ty.dsubst, Ty.tren]
        rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .glue φ T e B => by
        dsimp only [Ty.shiftDT_glue, Ty.dsubst, Ty.tren]
        rw [Cof.dshiftAt_eq, T.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          e.shiftDT_eq dcut ddelta hd tcut tdelta hn, B.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .list A => by
        dsimp only [Ty.shiftDT_list, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .s1 => rfl
    | .susp A => by
        dsimp only [Ty.shiftDT_susp, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .trunc A => by
        dsimp only [Ty.shiftDT_trunc, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .id A a0 a1 => by
        dsimp only [Ty.shiftDT_id, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          a0.shiftDT_eq dcut ddelta hd tcut tdelta hn, a1.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .quot A R => by
        dsimp only [Ty.shiftDT_quot, Ty.dsubst, Ty.tren]
        rw [TRen.shiftAt_lift2, A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          R.shiftDT_eq dcut ddelta hd (tcut + 2) tdelta (le_addk 2 hn)]
    | .pushout A B C f g => by
        dsimp only [Ty.shiftDT_pushout, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn, B.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          C.shiftDT_eq dcut ddelta hd tcut tdelta hn, f.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          g.shiftDT_eq dcut ddelta hd tcut tdelta hn]

  theorem Tm.shiftDT_eq {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
      (t : Tm d n) →
        t.shiftDT dcut ddelta hd tcut tdelta hn =
          (t.dsubst (DSub.shiftAt dcut ddelta hd)).tren (TRen.shiftAt tcut tdelta hn)
    | .var x => by
        dsimp only [Tm.shiftDT_var, Tm.dsubst, Tm.tren, TRen.shiftAt]
        split <;> rfl
    | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .abort
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .nil | .base | .cS1 _
    | .north | .south => rfl
    | .emptyRec C t => by
        dsimp only [Tm.shiftDT_emptyRec, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .boolRec C t u0 u1 => by
        dsimp only [Tm.shiftDT_boolRec, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          u0.shiftDT_eq dcut ddelta hd tcut tdelta hn, u1.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .succ t => by
        dsimp only [Tm.shiftDT_succ, Tm.dsubst, Tm.tren]; rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .natRec C z s t => by
        dsimp only [Tm.shiftDT_natRec, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, TRen.shiftAt_lift2,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          z.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          s.shiftDT_eq dcut ddelta hd (tcut + 2) tdelta (le_addk 2 hn),
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .inl t => by
        dsimp only [Tm.shiftDT_inl, Tm.dsubst, Tm.tren]; rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .inr t => by
        dsimp only [Tm.shiftDT_inr, Tm.dsubst, Tm.tren]; rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .sumRec C u v t => by
        dsimp only [Tm.shiftDT_sumRec, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          u.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          v.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .lam A t => by
        dsimp only [Tm.shiftDT_lam, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          t.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn)]
    | .app f u => by
        dsimp only [Tm.shiftDT_app, Tm.dsubst, Tm.tren]
        rw [f.shiftDT_eq dcut ddelta hd tcut tdelta hn, u.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .pair t u => by
        dsimp only [Tm.shiftDT_pair, Tm.dsubst, Tm.tren]
        rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn, u.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .fst t => by
        dsimp only [Tm.shiftDT_fst, Tm.dsubst, Tm.tren]; rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .snd t => by
        dsimp only [Tm.shiftDT_snd, Tm.dsubst, Tm.tren]; rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .plam t => by
        dsimp only [Tm.shiftDT_plam, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, t.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn]
    | .papp p r => by
        dsimp only [Tm.shiftDT_papp, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, p.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .split φ t ψ u => by
        dsimp only [Tm.shiftDT_split, Tm.dsubst, Tm.tren]
        rw [Cof.dshiftAt_eq, Cof.dshiftAt_eq,
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn, u.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .com A r r' φ t b => by
        dsimp only [Tm.shiftDT_com, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, Dim.dshiftAt_eq, Dim.dshiftAt_eq, Cof.dshiftAt_eq,
          A.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          t.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .fhcom A r r' φ t b => by
        dsimp only [Tm.shiftDT_fhcom, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, Dim.dshiftAt_eq, Dim.dshiftAt_eq, Cof.dshiftAt_eq,
          A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          t.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .ann t A => by
        dsimp only [Tm.shiftDT_ann, Tm.dsubst, Tm.tren]
        rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn, A.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cSum a b => by
        dsimp only [Tm.shiftDT_cSum, Tm.dsubst, Tm.tren]
        rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn, b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cPi a b => by
        dsimp only [Tm.shiftDT_cPi, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, a.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          b.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn)]
    | .cSigma a b => by
        dsimp only [Tm.shiftDT_cSigma, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, a.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          b.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn)]
    | .cPathP a a0 a1 => by
        dsimp only [Tm.shiftDT_cPathP, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, a.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          a0.shiftDT_eq dcut ddelta hd tcut tdelta hn, a1.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cGlue φ t e b => by
        dsimp only [Tm.shiftDT_cGlue, Tm.dsubst, Tm.tren]
        rw [Cof.dshiftAt_eq, t.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          e.shiftDT_eq dcut ddelta hd tcut tdelta hn, b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .lift a => by
        dsimp only [Tm.shiftDT_lift, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .glueTm φ T e B t a => by
        dsimp only [Tm.shiftDT_glueTm, Tm.dsubst, Tm.tren]
        rw [Cof.dshiftAt_eq, T.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          e.shiftDT_eq dcut ddelta hd tcut tdelta hn, B.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn, a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .unglue φ e B g => by
        dsimp only [Tm.shiftDT_unglue, Tm.dsubst, Tm.tren]
        rw [Cof.dshiftAt_eq, e.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          B.shiftDT_eq dcut ddelta hd tcut tdelta hn, g.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cons h t => by
        dsimp only [Tm.shiftDT_cons, Tm.dsubst, Tm.tren]
        rw [h.shiftDT_eq dcut ddelta hd tcut tdelta hn, t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .listRec C z c xs => by
        dsimp only [Tm.shiftDT_listRec, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, TRen.shiftAt_lift3,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          z.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          c.shiftDT_eq dcut ddelta hd (tcut + 3) tdelta (le_addk 3 hn),
          xs.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cList a => by
        dsimp only [Tm.shiftDT_cList, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .loop r => by
        dsimp only [Tm.shiftDT_loop, Tm.dsubst, Tm.tren]; rw [Dim.dshiftAt_eq]
    | .s1Rec C b l x => by
        dsimp only [Tm.shiftDT_s1Rec, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, TRen.shiftAt_lift,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          b.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          l.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          x.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .merid a r => by
        dsimp only [Tm.shiftDT_merid, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .suspRec C nTerm sTerm m x => by
        dsimp only [Tm.shiftDT_suspRec, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, TRen.shiftAt_lift,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          nTerm.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          sTerm.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          m.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) (tcut + 1) tdelta (le_addk 1 hn),
          x.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .coeHit A r r' b => by
        dsimp only [Tm.shiftDT_coeHit, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, Dim.dshiftAt_eq, Dim.dshiftAt_eq,
          A.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cSusp a => by
        dsimp only [Tm.shiftDT_cSusp, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .inTrunc a => by
        dsimp only [Tm.shiftDT_inTrunc, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .squash x y r => by
        dsimp only [Tm.shiftDT_squash, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, x.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          y.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .truncRec C f sq x => by
        dsimp only [Tm.shiftDT_truncRec, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          f.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          sq.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          x.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cTrunc a => by
        dsimp only [Tm.shiftDT_cTrunc, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .idIn φ p => by
        dsimp only [Tm.shiftDT_idIn, Tm.dsubst, Tm.tren]
        rw [Cof.dshiftAt_eq, p.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .idRec A a0 C dTerm e => by
        dsimp only [Tm.shiftDT_idRec, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift2,
          A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          a0.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          C.shiftDT_eq dcut ddelta hd (tcut + 2) tdelta (le_addk 2 hn),
          dTerm.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          e.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cId a a0 a1 => by
        dsimp only [Tm.shiftDT_cId, Tm.dsubst, Tm.tren]
        rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          a0.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          a1.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .quotIn a => by
        dsimp only [Tm.shiftDT_quotIn, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .quotEq a0 a1 rel r => by
        dsimp only [Tm.shiftDT_quotEq, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, a0.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          a1.shiftDT_eq dcut ddelta hd tcut tdelta hn, rel.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .quotTrunc x y p q r s => by
        dsimp only [Tm.shiftDT_quotTrunc, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, Dim.dshiftAt_eq, x.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          y.shiftDT_eq dcut ddelta hd tcut tdelta hn, p.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          q.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .quotRec C f eq tr x => by
        dsimp only [Tm.shiftDT_quotRec, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          f.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          eq.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          tr.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          x.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cQuot a r => by
        dsimp only [Tm.shiftDT_cQuot, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift2, a.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          r.shiftDT_eq dcut ddelta hd (tcut + 2) tdelta (le_addk 2 hn)]
    | .inlP a => by
        dsimp only [Tm.shiftDT_inlP, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .inrP b => by
        dsimp only [Tm.shiftDT_inrP, Tm.dsubst, Tm.tren]; rw [b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .glueP f g c r => by
        dsimp only [Tm.shiftDT_glueP, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, f.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          g.shiftDT_eq dcut ddelta hd tcut tdelta hn, c.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .pushoutRec M fl fr fg x => by
        dsimp only [Tm.shiftDT_pushoutRec, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, TRen.shiftAt_lift,
          M.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          fl.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          fr.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          fg.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) (tcut + 1) tdelta (le_addk 1 hn),
          x.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cPushout a b c f g => by
        dsimp only [Tm.shiftDT_cPushout, Tm.dsubst, Tm.tren]
        rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn, b.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          c.shiftDT_eq dcut ddelta hd tcut tdelta hn, f.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          g.shiftDT_eq dcut ddelta hd tcut tdelta hn]
end

theorem Ty.tshiftFast_eq {d n : Nat} (A : Ty d n) : A.tshiftFast = A.tshift := by
  simp only [Ty.tshiftFast, Ty.shiftDT_eq, DSub.shiftAt_zero_zero, TRen.shiftAt_zero_one,
    Ty.dsubst_id, Ty.tshift]

theorem Tm.tshiftFast_eq {d n : Nat} (t : Tm d n) : t.tshiftFast = t.tshift := by
  simp only [Tm.tshiftFast, Tm.shiftDT_eq, DSub.shiftAt_zero_zero, TRen.shiftAt_zero_one,
    Tm.dsubst_id, Tm.tshift]

theorem Ty.dshiftFast_eq {d n : Nat} (A : Ty d n) : A.dshiftFast = A.dshift := by
  simp only [Ty.dshiftFast, Ty.shiftDT_eq, DSub.shiftAt_zero_one, TRen.shiftAt_zero_zero,
    Ty.tren_id, Ty.dshift]

theorem Tm.dshiftFast_eq {d n : Nat} (t : Tm d n) : t.dshiftFast = t.dshift := by
  simp only [Tm.dshiftFast, Tm.shiftDT_eq, DSub.shiftAt_zero_one, TRen.shiftAt_zero_zero,
    Tm.tren_id, Tm.dshift]

theorem Ty.closedShiftFast_eq {d n : Nat} (A : Ty 0 0) :
    A.closedShiftFast (d := d) (n := n) = A.closedShift := by
  cases d with
  | zero =>
      cases n with
      | zero =>
          simp only [Ty.closedShiftFast, Ty.closedShift]
          have hd : DSub.closed (d := 0) = DSub.id := by funext i; exact Fin.elim0 i
          have ht : TRen.closed (n := 0) = TRen.id := by funext x; exact Fin.elim0 x
          rw [hd, Ty.dsubst_id, ht, Ty.tren_id]
      | succ n =>
          simp only [Ty.closedShiftFast, Ty.shiftDT_eq, DSub.shiftAt_closed, TRen.shiftAt_closed,
            Ty.closedShift]
  | succ d =>
      simp only [Ty.closedShiftFast, Ty.shiftDT_eq, DSub.shiftAt_closed, TRen.shiftAt_closed,
        Ty.closedShift]

theorem Tm.closedShiftFast_eq {d n : Nat} (t : Tm 0 0) :
    t.closedShiftFast (d := d) (n := n) = t.closedShift := by
  cases d with
  | zero =>
      cases n with
      | zero =>
          simp only [Tm.closedShiftFast, Tm.closedShift]
          have hd : DSub.closed (d := 0) = DSub.id := by funext i; exact Fin.elim0 i
          have ht : TRen.closed (n := 0) = TRen.id := by funext x; exact Fin.elim0 x
          rw [hd, Tm.dsubst_id, ht, Tm.tren_id]
      | succ n =>
          simp only [Tm.closedShiftFast, Tm.shiftDT_eq, DSub.shiftAt_closed, TRen.shiftAt_closed,
            Tm.closedShift]
  | succ d =>
      simp only [Tm.closedShiftFast, Tm.shiftDT_eq, DSub.shiftAt_closed, TRen.shiftAt_closed,
        Tm.closedShift]

theorem Ty.listMotiveFast_eq {d n : Nat} (A : Ty d (n + 1)) :
    A.listMotiveFast = A.tren TRen.listMotive := by
  simp only [Ty.listMotiveFast, Ty.shiftDT_eq, DSub.shiftAt_zero_zero, TRen.shiftAt_listMotive,
    Ty.dsubst_id]

private theorem Ctx.lookupFastAux_eq {d n : Nat} :
    ∀ {m : Nat} (shift : Nat) (hm : m + shift = n) (Γ : Ctx d m) (k : Nat) (hk : k < m),
      Γ.lookupFastAux shift hm k hk = (Γ.lookup ⟨k, hk⟩).tren (TRen.shiftAt 0 shift (by omega))
  | _ + 1, shift, hm, .snoc _ A, 0, _ => by
      simp only [Ctx.lookupFastAux, Ctx.lookup, Ty.tshift, Ty.shiftDT_eq,
        DSub.shiftAt_zero_zero, Ty.dsubst_id, Ty.tren_comp, TRen.comp_shift_shiftAt0]
  | _ + 1, shift, hm, .snoc Γ _, k + 1, hk => by
      simp only [Ctx.lookupFastAux, Ctx.lookup, Ty.tshift, Ty.tren_comp, TRen.comp_shift_shiftAt0]
      exact Γ.lookupFastAux_eq (shift + 1) (by omega) k (Nat.lt_of_succ_lt_succ hk)

theorem Ctx.lookupFast_eq {d n : Nat} (Γ : Ctx d n) (x : Fin n) :
    Γ.lookupFast x = Γ.lookup x := by
  simp only [Ctx.lookupFast, Ctx.lookupFastAux_eq, TRen.shiftAt_zero_zero, Ty.tren_id]

theorem Ctx.dshiftFast_eq {d : Nat} : ∀ {n : Nat} (Γ : Ctx d n), Γ.dshiftFast = Γ.dshift
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
      simp only [Ctx.dshiftFast, Ctx.dshift, Ctx.dsubst, Ty.dshiftFast_eq, Ctx.dshiftFast_eq Γ]

/-! ## 3. Defunctionalized Zero-Closure Term Substitution (`FastTSub`, `tsubstFast`) -/

/-- Declarative parallel spine substitution: maps `0..k-1` to `args[k-1]..args[0]`
    and shifts outer variables down by `k`. -/
def TSub.spine {d m k : Nat} (args : Array (Tm d m)) (hlen : args.size = k) : TSub d m (m + k) :=
  fun x =>
    if h : x.val < k then args[k - 1 - x.val]'(by omega)
    else .var ⟨x.val - k, by omega⟩

/-- Declarative form of `FastTSub.head`: `0 ↦ u`, `x + 1 ↦ x + 1 + k`. -/
def TSub.head {d n : Nat} (k : Nat) (u : Tm d (n + k + 1)) : TSub d (n + k + 1) (n + 1) :=
  Fin.cases u (fun x => .var ⟨x.val + 1 + k, by omega⟩)

/-- Specification map from `FastTSub` back to declarative `TSub`. -/
def FastTSub.toTSub {d m n : Nat} : FastTSub d m n → TSub d m n
  | .single u => TSub.single u
  | .pair2 u1 u0 => TSub.pair2 u1 u0
  | .pair3 u2 u1 u0 => TSub.pair3 u2 u1 u0
  | .replace0 u => TSub.replace0 u
  | .natStep => TSub.natStep
  | .listStep => TSub.listStep
  | .inlSub => TSub.inlSub
  | .inrSub => TSub.inrSub
  | .suspMerid => TSub.suspMerid
  | .inTruncSub => TSub.inTruncSub
  | .quotInSub => TSub.quotInSub
  | .head k u => TSub.head k u
  | .spine args hlen => TSub.spine args hlen

/-! The cases of `shiftTerm`, by `rfl` for the `Id` instance of `shiftTermM`. -/

theorem shiftTerm_run {d0 m0 d : Nat} (dd td : Nat) (hd : d0 + dd = d) (u : Tm d0 m0) :
    Id.run (shiftTermM dd td hd u) = shiftTerm dd td hd u := rfl

theorem shiftTerm_zero_zero {d0 m0 : Nat} (hd : d0 + 0 = d0) (u : Tm d0 m0) :
    shiftTerm 0 0 hd u = u := rfl

theorem shiftTerm_zero_succ {d0 m0 d : Nat} (td : Nat) (hd : d0 + 0 = d) (u : Tm d0 m0) :
    shiftTerm 0 (td + 1) hd u = u.shiftDT 0 0 (by omega) 0 (td + 1) (Nat.le_refl _) := rfl

theorem shiftTerm_succ {d0 m0 d : Nat} (dd td : Nat) (hd : d0 + (dd + 1) = d) (u : Tm d0 m0) :
    shiftTerm (dd + 1) td hd u = u.shiftDT 0 (dd + 1) (by omega) 0 td (Nat.le_refl _) := rfl

/-- Shift a term by `(dd, td)` in one pass, with an $O(1)$ identity short-circuit at `(0, 0)`. -/
theorem shiftTerm_eq {d0 m0 : Nat} (dd td : Nat) (u : Tm d0 m0) :
    shiftTerm dd td rfl u =
      (u.dsubst (DSub.shiftAt 0 dd (Nat.le_refl _))).tren (TRen.shiftAt 0 td (Nat.le_refl _)) := by
  cases dd with
  | zero =>
      cases td with
      | zero =>
          simp only [shiftTerm_zero_zero, DSub.shiftAt_zero_zero, TRen.shiftAt_zero_zero,
            Tm.dsubst_id, Tm.tren_id]
      | succ td => simp only [shiftTerm_zero_succ, Tm.shiftDT_eq]
  | succ dd => simp only [shiftTerm_succ, Tm.shiftDT_eq]

/-- Apply a `FastTSub` to a variable under `dd` dimension binders and `td` term binders
    with zero closures and zero `Fin.cases`. -/
private def TSub.dshiftN {d m n : Nat} : (dd : Nat) → TSub d m n → TSub (d + dd) m n
  | 0, γ => γ
  | dd + 1, γ => TSub.dshift (TSub.dshiftN dd γ)

private def TSub.liftN {d m n : Nat} : (td : Nat) → TSub d m n → TSub d (m + td) (n + td)
  | 0, γ => γ
  | td + 1, γ => TSub.lift (TSub.liftN td γ)

private theorem TSub.dshift_lift {d m n : Nat} (γ : TSub d m n) :
    TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]

private theorem TSub.dshift_liftN {d m n : Nat} :
    ∀ (td : Nat) (γ : TSub d m n),
      TSub.dshift (TSub.liftN td γ) = TSub.liftN td (TSub.dshift γ)
  | 0, _ => rfl
  | td + 1, γ => by
      simp only [TSub.liftN, TSub.dshift_lift, TSub.dshift_liftN td γ]

private theorem TSub.dshiftN_apply {d m n : Nat} :
    ∀ (dd : Nat) (γ : TSub d m n) (x : Fin n),
      TSub.dshiftN dd γ x = (γ x).dsubst (DSub.shiftAt 0 dd (Nat.le_refl _))
  | 0, γ, x => by simp only [TSub.dshiftN, DSub.shiftAt_zero_zero, Tm.dsubst_id]
  | dd + 1, γ, x => by
      simp only [TSub.dshiftN, TSub.dshift, TSub.dsubst, TSub.dshiftN_apply dd γ x,
        Tm.dsubst_comp, DSub.comp_shift_shiftAt0]

private theorem TSub.liftN_apply {d m n : Nat} :
    ∀ (td : Nat) (γ : TSub d m n) (x : Fin (n + td)),
      TSub.liftN td γ x =
        if h : x.val < td then .var ⟨x.val, by omega⟩
        else (γ ⟨x.val - td, by omega⟩).tren (TRen.shiftAt 0 td (Nat.le_refl _))
  | 0, γ, x => by
      simp only [TSub.liftN, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero,
        TRen.shiftAt_zero_zero, Tm.tren_id, Fin.eta]
  | td + 1, γ, x => by
      refine Fin.cases ?_ (fun j => ?_) x
      · simp only [TSub.liftN, TSub.lift, Fin.cases_zero, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
        rfl
      · simp only [TSub.liftN, TSub.lift, Fin.cases_succ, TSub.liftN_apply td γ j, Fin.val_succ]
        by_cases h : j.val < td
        · have h' : j.val + 1 < td + 1 := by omega
          simp only [h, h', ↓reduceDIte, Tm.tren, TRen.shift, Fin.succ]
        · have h' : ¬ (j.val + 1 < td + 1) := by omega
          simp only [h, h', ↓reduceDIte, Tm.tren_comp, TRen.comp_shift_shiftAt0_left]
          have hsub : j.val + 1 - (td + 1) = j.val - td := by omega
          simp only [hsub]

private theorem fin_cases_nat {n : Nat} {α : Type} (z : α) (s : Fin n → α) (k : Nat) (hk : k < n + 1) :
    Fin.cases z s ⟨k, hk⟩ = if h : k = 0 then z else s ⟨k - 1, by omega⟩ := by
  cases k with
  | zero => simp only [↓reduceDIte]; exact Fin.cases_zero (motive := fun _ => α)
  | succ k => simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel]; exact Fin.cases_succ (motive := fun _ => α) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem FastTSub.applyVar_eq {d0 m0 n0 : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat)
    (x : Fin (n0 + td)) :
    s.applyVar dd td rfl rfl x = TSub.liftN td (TSub.dshiftN dd s.toTSub) x := by
  rw [TSub.liftN_apply]
  unfold FastTSub.applyVar FastTSub.applyVarM
  by_cases hlt : x.val < td
  · simp only [hlt, ↓reduceDIte, Id.run_pure]
  · simp only [hlt, ↓reduceDIte, TSub.dshiftN_apply]
    cases s with
    | single u =>
        simp only [FastTSub.toTSub, TSub.single, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, shiftTerm_run, shiftTerm_eq]
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero]
          congr 1; apply Fin.ext; dsimp only; omega
    | pair2 u1 u0 =>
        simp only [FastTSub.toTSub, TSub.pair2, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, shiftTerm_run, shiftTerm_eq]
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte]
          by_cases h1 : x.val = td + 1
          · have hs1 : x.val - td - 1 = 0 := by omega
            simp only [hs1, ↓reduceDIte]; simp only [h1, ↓reduceDIte, shiftTerm_run, shiftTerm_eq]
          · have hs1 : x.val - td - 1 ≠ 0 := by omega
            simp only [hs1, ↓reduceDIte]; simp only [h1, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
              Nat.not_lt_zero]
            congr 1; apply Fin.ext; dsimp only; omega
    | pair3 u2 u1 u0 =>
        simp only [FastTSub.toTSub, TSub.pair3, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, shiftTerm_run, shiftTerm_eq]
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte]
          by_cases h1 : x.val = td + 1
          · have hs1 : x.val - td - 1 = 0 := by omega
            simp only [hs1, ↓reduceDIte]; simp only [h1, ↓reduceDIte, shiftTerm_run, shiftTerm_eq]
          · have hs1 : x.val - td - 1 ≠ 0 := by omega
            simp only [hs1, ↓reduceDIte]; simp only [h1, ↓reduceDIte]
            by_cases h2 : x.val = td + 2
            · have hs2 : x.val - td - 1 - 1 = 0 := by omega
              simp only [hs2, ↓reduceDIte]; simp only [h2, ↓reduceDIte, shiftTerm_run, shiftTerm_eq]
            · have hs2 : x.val - td - 1 - 1 ≠ 0 := by omega
              simp only [hs2, ↓reduceDIte]; simp only [h2, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
                Nat.not_lt_zero]
              congr 1; apply Fin.ext; dsimp only; omega
    | replace0 u =>
        simp only [FastTSub.toTSub, TSub.replace0, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, shiftTerm_run, shiftTerm_eq]
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | natStep =>
        simp only [FastTSub.toTSub, TSub.natStep, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero]
          congr 2; apply Fin.ext; change td + 1 = 1 % (_ + 2) + td; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | listStep =>
        simp only [FastTSub.toTSub, TSub.listStep, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero]
          congr 1
          · congr 1; apply Fin.ext; change td + 2 = 2 % (_ + 3) + td; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · congr 1; apply Fin.ext; change td + 1 = 1 % (_ + 3) + td; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | inlSub =>
        simp only [FastTSub.toTSub, TSub.inlSub, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_zero]
          congr 2; apply Fin.ext; dsimp only; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | inrSub =>
        simp only [FastTSub.toTSub, TSub.inrSub, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_zero]
          congr 2; apply Fin.ext; dsimp only; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | suspMerid =>
        simp only [FastTSub.toTSub, TSub.suspMerid, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Dim.subst, DSub.shiftAt, Nat.not_lt_zero, Fin.val_zero]
          congr 1
          · congr 1; apply Fin.ext; dsimp only; omega
          · congr 1; apply Fin.ext; dsimp only; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | inTruncSub =>
        simp only [FastTSub.toTSub, TSub.inTruncSub, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_zero]
          congr 2; apply Fin.ext; dsimp only; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | quotInSub =>
        simp only [FastTSub.toTSub, TSub.quotInSub, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_zero]
          congr 2; apply Fin.ext; dsimp only; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | head k u =>
        simp only [FastTSub.toTSub, TSub.head, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, shiftTerm_run, shiftTerm_eq]
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero]
          congr 1; apply Fin.ext; dsimp only; omega
    | spine args hlen =>
        subst hlen
        simp only [FastTSub.toTSub, TSub.spine]
        by_cases hsp : x.val < td + args.size
        · have hsub : x.val - td < args.size := by omega
          simp only [hsp, hsub, ↓reduceDIte, shiftTerm_run, shiftTerm_eq]
          have hidx : td + args.size - 1 - x.val = args.size - 1 - (x.val - td) := by omega
          simp only [hidx]
        · have hsub : ¬ (x.val - td < args.size) := by omega
          simp only [hsp, hsub, ↓reduceDIte, Id.run_pure, Tm.dsubst, Tm.tren, TRen.shiftAt, Nat.not_lt_zero]
          congr 1; apply Fin.ext; dsimp only; omega

/-! The defining equations of the plain term substitution, one per case, hold by `rfl` for the
    `Id` instance; proofs unfold `tsubstFastAt` through them. -/

theorem Ty.tsubstFastAt_empty {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Ty.tsubstFastAt s dd td hd hn .empty =
      .empty := rfl

theorem Ty.tsubstFastAt_unit {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Ty.tsubstFastAt s dd td hd hn .unit =
      .unit := rfl

theorem Ty.tsubstFastAt_bool {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Ty.tsubstFastAt s dd td hd hn .bool =
      .bool := rfl

theorem Ty.tsubstFastAt_nat {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Ty.tsubstFastAt s dd td hd hn .nat =
      .nat := rfl

theorem Ty.tsubstFastAt_sum {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A B} :
    Ty.tsubstFastAt s dd td hd hn (.sum A B) =
      .sum (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn) := rfl

theorem Ty.tsubstFastAt_pi {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A B} :
    Ty.tsubstFastAt s dd td hd hn (.pi A B) =
      .pi (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) := rfl

theorem Ty.tsubstFastAt_sigma {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A B} :
    Ty.tsubstFastAt s dd td hd hn (.sigma A B) =
      .sigma (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) := rfl

theorem Ty.tsubstFastAt_pathP {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A a0 a1} :
    Ty.tsubstFastAt s dd td hd hn (.pathP A a0 a1) =
      .pathP (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn) := rfl

theorem Ty.tsubstFastAt_u {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {l} :
    Ty.tsubstFastAt s dd td hd hn (.u l) =
      .u l := rfl

theorem Ty.tsubstFastAt_el {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a} :
    Ty.tsubstFastAt s dd td hd hn (.el a) =
      .el (a.tsubstFastAt s dd td hd hn) := rfl

theorem Ty.tsubstFastAt_glue {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {φ T e B} :
    Ty.tsubstFastAt s dd td hd hn (.glue φ T e B) =
      .glue φ (T.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn) := rfl

theorem Ty.tsubstFastAt_list {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A} :
    Ty.tsubstFastAt s dd td hd hn (.list A) =
      .list (A.tsubstFastAt s dd td hd hn) := rfl

theorem Ty.tsubstFastAt_s1 {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Ty.tsubstFastAt s dd td hd hn .s1 =
      .s1 := rfl

theorem Ty.tsubstFastAt_susp {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A} :
    Ty.tsubstFastAt s dd td hd hn (.susp A) =
      .susp (A.tsubstFastAt s dd td hd hn) := rfl

theorem Ty.tsubstFastAt_trunc {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A} :
    Ty.tsubstFastAt s dd td hd hn (.trunc A) =
      .trunc (A.tsubstFastAt s dd td hd hn) := rfl

theorem Ty.tsubstFastAt_id {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A a0 a1} :
    Ty.tsubstFastAt s dd td hd hn (.id A a0 a1) =
      .id (A.tsubstFastAt s dd td hd hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn) := rfl

theorem Ty.tsubstFastAt_quot {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A R} :
    Ty.tsubstFastAt s dd td hd hn (.quot A R) =
      .quot (A.tsubstFastAt s dd td hd hn) (R.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) := rfl

theorem Ty.tsubstFastAt_pushout {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A B C f g} :
    Ty.tsubstFastAt s dd td hd hn (.pushout A B C f g) =
      .pushout (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn) (C.tsubstFastAt s dd td hd hn) (f.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_var {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {x} :
    Tm.tsubstFastAt s dd td hd hn (.var x) =
      s.applyVar dd td hd hn x := rfl

theorem Tm.tsubstFastAt_const {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {c ls} :
    Tm.tsubstFastAt s dd td hd hn (.const c ls) =
      .const c ls := rfl

theorem Tm.tsubstFastAt_emptyRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C t} :
    Tm.tsubstFastAt s dd td hd hn (.emptyRec C t) =
      .emptyRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_tt {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Tm.tsubstFastAt s dd td hd hn .tt =
      .tt := rfl

theorem Tm.tsubstFastAt_true {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Tm.tsubstFastAt s dd td hd hn .true =
      .true := rfl

theorem Tm.tsubstFastAt_false {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Tm.tsubstFastAt s dd td hd hn .false =
      .false := rfl

theorem Tm.tsubstFastAt_boolRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C t u0 u1} :
    Tm.tsubstFastAt s dd td hd hn (.boolRec C t u0 u1) =
      .boolRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn) (u0.tsubstFastAt s dd td hd hn) (u1.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_zero {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Tm.tsubstFastAt s dd td hd hn .zero =
      .zero := rfl

theorem Tm.tsubstFastAt_natLit {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {k} :
    Tm.tsubstFastAt s dd td hd hn (.natLit k) =
      .natLit k := rfl

theorem Tm.tsubstFastAt_succ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {t} :
    Tm.tsubstFastAt s dd td hd hn (.succ t) =
      .succ (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_natRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C z sTerm t} :
    Tm.tsubstFastAt s dd td hd hn (.natRec C z sTerm t) =
      .natRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (z.tsubstFastAt s dd td hd hn) (sTerm.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_inl {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {t} :
    Tm.tsubstFastAt s dd td hd hn (.inl t) =
      .inl (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_inr {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {t} :
    Tm.tsubstFastAt s dd td hd hn (.inr t) =
      .inr (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_sumRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C u v t} :
    Tm.tsubstFastAt s dd td hd hn (.sumRec C u v t) =
      .sumRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (u.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (v.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_lam {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A t} :
    Tm.tsubstFastAt s dd td hd hn (.lam A t) =
      .lam (A.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) := rfl

theorem Tm.tsubstFastAt_app {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {f u} :
    Tm.tsubstFastAt s dd td hd hn (.app f u) =
      .app (f.tsubstFastAt s dd td hd hn) (u.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_pair {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {t u} :
    Tm.tsubstFastAt s dd td hd hn (.pair t u) =
      .pair (t.tsubstFastAt s dd td hd hn) (u.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_fst {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {t} :
    Tm.tsubstFastAt s dd td hd hn (.fst t) =
      .fst (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_snd {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {t} :
    Tm.tsubstFastAt s dd td hd hn (.snd t) =
      .snd (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_plam {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {t} :
    Tm.tsubstFastAt s dd td hd hn (.plam t) =
      .plam (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) := rfl

theorem Tm.tsubstFastAt_papp {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {p r} :
    Tm.tsubstFastAt s dd td hd hn (.papp p r) =
      .papp (p.tsubstFastAt s dd td hd hn) r := rfl

theorem Tm.tsubstFastAt_abort {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Tm.tsubstFastAt s dd td hd hn .abort =
      .abort := rfl

theorem Tm.tsubstFastAt_split {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {φ t ψ u} :
    Tm.tsubstFastAt s dd td hd hn (.split φ t ψ u) =
      .split φ (t.tsubstFastAt s dd td hd hn) ψ (u.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_com {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A r r' φ t b} :
    Tm.tsubstFastAt s dd td hd hn (.com A r r' φ t b) =
      .com (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) r r' φ (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (b.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_fhcom {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A r r' φ t b} :
    Tm.tsubstFastAt s dd td hd hn (.fhcom A r r' φ t b) =
      .fhcom (A.tsubstFastAt s dd td hd hn) r r' φ (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (b.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_ann {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {t A} :
    Tm.tsubstFastAt s dd td hd hn (.ann t A) =
      .ann (t.tsubstFastAt s dd td hd hn) (A.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cEmpty {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {l} :
    Tm.tsubstFastAt s dd td hd hn (.cEmpty l) =
      .cEmpty l := rfl

theorem Tm.tsubstFastAt_cUnit {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {l} :
    Tm.tsubstFastAt s dd td hd hn (.cUnit l) =
      .cUnit l := rfl

theorem Tm.tsubstFastAt_cBool {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {l} :
    Tm.tsubstFastAt s dd td hd hn (.cBool l) =
      .cBool l := rfl

theorem Tm.tsubstFastAt_cNat {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {l} :
    Tm.tsubstFastAt s dd td hd hn (.cNat l) =
      .cNat l := rfl

theorem Tm.tsubstFastAt_cU {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {l j} :
    Tm.tsubstFastAt s dd td hd hn (.cU l j) =
      .cU l j := rfl

theorem Tm.tsubstFastAt_cSum {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a b} :
    Tm.tsubstFastAt s dd td hd hn (.cSum a b) =
      .cSum (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cPi {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a b} :
    Tm.tsubstFastAt s dd td hd hn (.cPi a b) =
      .cPi (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) := rfl

theorem Tm.tsubstFastAt_cSigma {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a b} :
    Tm.tsubstFastAt s dd td hd hn (.cSigma a b) =
      .cSigma (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) := rfl

theorem Tm.tsubstFastAt_cPathP {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a a0 a1} :
    Tm.tsubstFastAt s dd td hd hn (.cPathP a a0 a1) =
      .cPathP (a.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cGlue {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {φ t e b} :
    Tm.tsubstFastAt s dd td hd hn (.cGlue φ t e b) =
      .cGlue φ (t.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_lift {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a} :
    Tm.tsubstFastAt s dd td hd hn (.lift a) =
      .lift (a.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_glueTm {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {φ T e B t a} :
    Tm.tsubstFastAt s dd td hd hn (.glueTm φ T e B t a) =
      .glueTm φ (T.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd td hd hn) (a.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_unglue {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {φ e B g} :
    Tm.tsubstFastAt s dd td hd hn (.unglue φ e B g) =
      .unglue φ (e.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_nil {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Tm.tsubstFastAt s dd td hd hn .nil =
      .nil := rfl

theorem Tm.tsubstFastAt_cons {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {h t} :
    Tm.tsubstFastAt s dd td hd hn (.cons h t) =
      .cons (h.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_listRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C z c xs} :
    Tm.tsubstFastAt s dd td hd hn (.listRec C z c xs) =
      .listRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (z.tsubstFastAt s dd td hd hn) (c.tsubstFastAt s dd (td + 3) hd (eq_addk 3 hn)) (xs.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cList {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a} :
    Tm.tsubstFastAt s dd td hd hn (.cList a) =
      .cList (a.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_base {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Tm.tsubstFastAt s dd td hd hn .base =
      .base := rfl

theorem Tm.tsubstFastAt_loop {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {r} :
    Tm.tsubstFastAt s dd td hd hn (.loop r) =
      .loop r := rfl

theorem Tm.tsubstFastAt_s1Rec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C b l x} :
    Tm.tsubstFastAt s dd td hd hn (.s1Rec C b l x) =
      .s1Rec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (b.tsubstFastAt s dd td hd hn) (l.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (x.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cS1 {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {l} :
    Tm.tsubstFastAt s dd td hd hn (.cS1 l) =
      .cS1 l := rfl

theorem Tm.tsubstFastAt_north {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Tm.tsubstFastAt s dd td hd hn .north =
      .north := rfl

theorem Tm.tsubstFastAt_south {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
    Tm.tsubstFastAt s dd td hd hn .south =
      .south := rfl

theorem Tm.tsubstFastAt_merid {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a r} :
    Tm.tsubstFastAt s dd td hd hn (.merid a r) =
      .merid (a.tsubstFastAt s dd td hd hn) r := rfl

theorem Tm.tsubstFastAt_suspRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C nTerm sTerm m x} :
    Tm.tsubstFastAt s dd td hd hn (.suspRec C nTerm sTerm m x) =
      .suspRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (nTerm.tsubstFastAt s dd td hd hn) (sTerm.tsubstFastAt s dd td hd hn) (m.tsubstFastAt s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)) (x.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_coeHit {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A r r' b} :
    Tm.tsubstFastAt s dd td hd hn (.coeHit A r r' b) =
      .coeHit (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) r r' (b.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cSusp {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a} :
    Tm.tsubstFastAt s dd td hd hn (.cSusp a) =
      .cSusp (a.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_inTrunc {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a} :
    Tm.tsubstFastAt s dd td hd hn (.inTrunc a) =
      .inTrunc (a.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_squash {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {x y r} :
    Tm.tsubstFastAt s dd td hd hn (.squash x y r) =
      .squash (x.tsubstFastAt s dd td hd hn) (y.tsubstFastAt s dd td hd hn) r := rfl

theorem Tm.tsubstFastAt_truncRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C f sq x} :
    Tm.tsubstFastAt s dd td hd hn (.truncRec C f sq x) =
      .truncRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (f.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (sq.tsubstFastAt s dd td hd hn) (x.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cTrunc {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a} :
    Tm.tsubstFastAt s dd td hd hn (.cTrunc a) =
      .cTrunc (a.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_idIn {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {φ p} :
    Tm.tsubstFastAt s dd td hd hn (.idIn φ p) =
      .idIn φ (p.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_idRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A a0 C dTerm e} :
    Tm.tsubstFastAt s dd td hd hn (.idRec A a0 C dTerm e) =
      .idRec (A.tsubstFastAt s dd td hd hn) (a0.tsubstFastAt s dd td hd hn) (C.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) (dTerm.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cId {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a a0 a1} :
    Tm.tsubstFastAt s dd td hd hn (.cId a a0 a1) =
      .cId (a.tsubstFastAt s dd td hd hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_quotIn {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a} :
    Tm.tsubstFastAt s dd td hd hn (.quotIn a) =
      .quotIn (a.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_quotEq {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a0 a1 rel r} :
    Tm.tsubstFastAt s dd td hd hn (.quotEq a0 a1 rel r) =
      .quotEq (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn) (rel.tsubstFastAt s dd td hd hn) r := rfl

theorem Tm.tsubstFastAt_quotTrunc {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {x y p q r s'} :
    Tm.tsubstFastAt s dd td hd hn (.quotTrunc x y p q r s') =
      .quotTrunc (x.tsubstFastAt s dd td hd hn) (y.tsubstFastAt s dd td hd hn) (p.tsubstFastAt s dd td hd hn) (q.tsubstFastAt s dd td hd hn) r s' := rfl

theorem Tm.tsubstFastAt_quotRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C f eq tr x} :
    Tm.tsubstFastAt s dd td hd hn (.quotRec C f eq tr x) =
      .quotRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (f.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (eq.tsubstFastAt s dd td hd hn) (tr.tsubstFastAt s dd td hd hn) (x.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cQuot {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a r} :
    Tm.tsubstFastAt s dd td hd hn (.cQuot a r) =
      .cQuot (a.tsubstFastAt s dd td hd hn) (r.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) := rfl

theorem Tm.tsubstFastAt_inlP {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a} :
    Tm.tsubstFastAt s dd td hd hn (.inlP a) =
      .inlP (a.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_inrP {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {b} :
    Tm.tsubstFastAt s dd td hd hn (.inrP b) =
      .inrP (b.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_glueP {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {f g c r} :
    Tm.tsubstFastAt s dd td hd hn (.glueP f g c r) =
      .glueP (f.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn) (c.tsubstFastAt s dd td hd hn) r := rfl

theorem Tm.tsubstFastAt_pushoutRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {M fl fr fg x} :
    Tm.tsubstFastAt s dd td hd hn (.pushoutRec M fl fr fg x) =
      .pushoutRec (M.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (fl.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (fr.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (fg.tsubstFastAt s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)) (x.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cPushout {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a b c f g} :
    Tm.tsubstFastAt s dd td hd hn (.cPushout a b c f g) =
      .cPushout (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd td hd hn) (c.tsubstFastAt s dd td hd hn) (f.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn) := rfl

set_option maxHeartbeats 400000 in
mutual
  private theorem Ty.tsubstFastAt_eq {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
      (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      (A : Ty d n) →
        A.tsubstFastAt s dd td hd hn =
          match hd, hn with
          | rfl, rfl => A.tsubst (TSub.liftN td (TSub.dshiftN dd s.toTSub))
    | .empty | .unit | .bool | .nat | .u _ | .s1 => by subst hd; subst hn; rfl
    | .sum A B => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_sum, Ty.tsubst] at hA hB ⊢; rw [hA, hB]
    | .pi A B => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_pi, Ty.tsubst] at hA hB ⊢; rw [hA, hB]; rfl
    | .sigma A B => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_sigma, Ty.tsubst] at hA hB ⊢; rw [hA, hB]; rfl
    | .pathP A a0 a1 => by
        have hA := A.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have h1 := a1.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_pathP, Ty.tsubst] at hA h0 h1 ⊢
        rw [TSub.dshift_liftN, hA, h0, h1]; rfl
    | .el a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_el, Ty.tsubst] at ha ⊢; rw [ha]
    | .glue _ T e B => by
        have hT := T.tsubstFastAt_eq s dd td hd hn
        have he := e.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_glue, Ty.tsubst] at hT he hB ⊢; rw [hT, he, hB]
    | .list A => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_list, Ty.tsubst] at hA ⊢; rw [hA]
    | .susp A => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_susp, Ty.tsubst] at hA ⊢; rw [hA]
    | .trunc A => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_trunc, Ty.tsubst] at hA ⊢; rw [hA]
    | .id A a0 a1 => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have h1 := a1.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_id, Ty.tsubst] at hA h0 h1 ⊢; rw [hA, h0, h1]
    | .quot A R => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have hR := R.tsubstFastAt_eq s dd (td + 2) hd (Feijoa.Syntax.eq_addk 2 hn)
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_quot, Ty.tsubst] at hA hR ⊢; rw [hA, hR]; rfl
    | .pushout A B C f g => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd td hd hn
        have hC := C.tsubstFastAt_eq s dd td hd hn
        have hf := f.tsubstFastAt_eq s dd td hd hn
        have hg := g.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt_pushout, Ty.tsubst] at hA hB hC hf hg ⊢
        rw [hA, hB, hC, hf, hg]

  private theorem Tm.tsubstFastAt_eq {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
      (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      (t : Tm d n) →
        t.tsubstFastAt s dd td hd hn =
          match hd, hn with
          | rfl, rfl => t.tsubst (TSub.liftN td (TSub.dshiftN dd s.toTSub))
    | .var x => by subst hd; subst hn; exact s.applyVar_eq dd td x
    | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .abort
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .nil | .base | .loop _
    | .cS1 _ | .north | .south => by subst hd; subst hn; rfl
    | .emptyRec C t => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_emptyRec, Tm.tsubst] at hC ht ⊢; rw [hC, ht]; rfl
    | .boolRec C t u0 u1 => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have h0 := u0.tsubstFastAt_eq s dd td hd hn
        have h1 := u1.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_boolRec, Tm.tsubst] at hC ht h0 h1 ⊢
        rw [hC, ht, h0, h1]; rfl
    | .succ t => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_succ, Tm.tsubst] at ht ⊢; rw [ht]
    | .natRec C z sTerm t => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hz := z.tsubstFastAt_eq s dd td hd hn
        have hs := sTerm.tsubstFastAt_eq s dd (td + 2) hd (Feijoa.Syntax.eq_addk 2 hn)
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_natRec, Tm.tsubst] at hC hz hs ht ⊢
        rw [hC, hz, hs, ht]; rfl
    | .inl t => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_inl, Tm.tsubst] at ht ⊢; rw [ht]
    | .inr t => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_inr, Tm.tsubst] at ht ⊢; rw [ht]
    | .sumRec C u v t => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hu := u.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hv := v.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_sumRec, Tm.tsubst] at hC hu hv ht ⊢
        rw [hC, hu, hv, ht]; rfl
    | .lam A t => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have ht := t.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_lam, Tm.tsubst] at hA ht ⊢; rw [hA, ht]; rfl
    | .app f u => by
        have hf := f.tsubstFastAt_eq s dd td hd hn
        have hu := u.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_app, Tm.tsubst] at hf hu ⊢; rw [hf, hu]
    | .pair t u => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have hu := u.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_pair, Tm.tsubst] at ht hu ⊢; rw [ht, hu]
    | .fst t => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_fst, Tm.tsubst] at ht ⊢; rw [ht]
    | .snd t => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_snd, Tm.tsubst] at ht ⊢; rw [ht]
    | .plam t => by
        have ht := t.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_plam, Tm.tsubst] at ht ⊢
        rw [TSub.dshift_liftN, ht]; rfl
    | .papp p _ => by
        have hp := p.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_papp, Tm.tsubst] at hp ⊢; rw [hp]
    | .split _ t _ u => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have hu := u.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_split, Tm.tsubst] at ht hu ⊢; rw [ht, hu]
    | .com A _ _ _ t b => by
        have hA := A.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have ht := t.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_com, Tm.tsubst] at hA ht hb ⊢
        rw [TSub.dshift_liftN, hA, ht, hb]; rfl
    | .fhcom A _ _ _ t b => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have ht := t.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_fhcom, Tm.tsubst] at hA ht hb ⊢
        rw [TSub.dshift_liftN, hA, ht, hb]; rfl
    | .ann t A => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have hA := A.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_ann, Tm.tsubst] at ht hA ⊢; rw [ht, hA]
    | .cSum a b => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cSum, Tm.tsubst] at ha hb ⊢; rw [ha, hb]
    | .cPi a b => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hb := b.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cPi, Tm.tsubst] at ha hb ⊢; rw [ha, hb]; rfl
    | .cSigma a b => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hb := b.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cSigma, Tm.tsubst] at ha hb ⊢; rw [ha, hb]; rfl
    | .cPathP a a0 a1 => by
        have ha := a.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have h1 := a1.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cPathP, Tm.tsubst] at ha h0 h1 ⊢
        rw [TSub.dshift_liftN, ha, h0, h1]; rfl
    | .cGlue _ t e b => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have he := e.tsubstFastAt_eq s dd td hd hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cGlue, Tm.tsubst] at ht he hb ⊢; rw [ht, he, hb]
    | .lift a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_lift, Tm.tsubst] at ha ⊢; rw [ha]
    | .glueTm _ T e B t a => by
        have hT := T.tsubstFastAt_eq s dd td hd hn
        have he := e.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd td hd hn
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_glueTm, Tm.tsubst] at hT he hB ht ha ⊢
        rw [hT, he, hB, ht, ha]
    | .unglue _ e B g => by
        have he := e.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd td hd hn
        have hg := g.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_unglue, Tm.tsubst] at he hB hg ⊢; rw [he, hB, hg]
    | .cons h t => by
        have hh := h.tsubstFastAt_eq s dd td hd hn
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cons, Tm.tsubst] at hh ht ⊢; rw [hh, ht]
    | .listRec C z c xs => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hz := z.tsubstFastAt_eq s dd td hd hn
        have hc := c.tsubstFastAt_eq s dd (td + 3) hd (Feijoa.Syntax.eq_addk 3 hn)
        have hxs := xs.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_listRec, Tm.tsubst] at hC hz hc hxs ⊢
        rw [hC, hz, hc, hxs]; rfl
    | .cList a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cList, Tm.tsubst] at ha ⊢; rw [ha]
    | .s1Rec C b l x => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hb := b.tsubstFastAt_eq s dd td hd hn
        have hl := l.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_s1Rec, Tm.tsubst] at hC hb hl hx ⊢
        rw [TSub.dshift_liftN, hC, hb, hl, hx]; rfl
    | .merid a _ => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_merid, Tm.tsubst] at ha ⊢; rw [ha]
    | .suspRec C nTerm sTerm m x => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hnT := nTerm.tsubstFastAt_eq s dd td hd hn
        have hsT := sTerm.tsubstFastAt_eq s dd td hd hn
        have hm := m.tsubstFastAt_eq s (dd + 1) (td + 1) (Feijoa.Syntax.eq_addk 1 hd) (Feijoa.Syntax.eq_addk 1 hn)
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_suspRec, Tm.tsubst] at hC hnT hsT hm hx ⊢
        rw [TSub.dshift_liftN, hC, hnT, hsT, hm, hx]; rfl
    | .coeHit A _ _ b => by
        have hA := A.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_coeHit, Tm.tsubst] at hA hb ⊢
        rw [TSub.dshift_liftN, hA, hb]; rfl
    | .cSusp a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cSusp, Tm.tsubst] at ha ⊢; rw [ha]
    | .inTrunc a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_inTrunc, Tm.tsubst] at ha ⊢; rw [ha]
    | .squash x y _ => by
        have hx := x.tsubstFastAt_eq s dd td hd hn
        have hy := y.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_squash, Tm.tsubst] at hx hy ⊢; rw [hx, hy]
    | .truncRec C f sq x => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hf := f.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hsq := sq.tsubstFastAt_eq s dd td hd hn
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_truncRec, Tm.tsubst] at hC hf hsq hx ⊢
        rw [hC, hf, hsq, hx]; rfl
    | .cTrunc a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cTrunc, Tm.tsubst] at ha ⊢; rw [ha]
    | .idIn _ p => by
        have hp := p.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_idIn, Tm.tsubst] at hp ⊢; rw [hp]
    | .idRec A a0 C dTerm e => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have hC := C.tsubstFastAt_eq s dd (td + 2) hd (Feijoa.Syntax.eq_addk 2 hn)
        have hdT := dTerm.tsubstFastAt_eq s dd td hd hn
        have he := e.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_idRec, Tm.tsubst] at hA h0 hC hdT he ⊢
        rw [hA, h0, hC, hdT, he]; rfl
    | .cId a a0 a1 => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have h1 := a1.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cId, Tm.tsubst] at ha h0 h1 ⊢; rw [ha, h0, h1]
    | .quotIn a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_quotIn, Tm.tsubst] at ha ⊢; rw [ha]
    | .quotEq a0 a1 rel _ => by
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have h1 := a1.tsubstFastAt_eq s dd td hd hn
        have hr := rel.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_quotEq, Tm.tsubst] at h0 h1 hr ⊢; rw [h0, h1, hr]
    | .quotTrunc x y p q _ _ => by
        have hx := x.tsubstFastAt_eq s dd td hd hn
        have hy := y.tsubstFastAt_eq s dd td hd hn
        have hp := p.tsubstFastAt_eq s dd td hd hn
        have hq := q.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_quotTrunc, Tm.tsubst] at hx hy hp hq ⊢; rw [hx, hy, hp, hq]
    | .quotRec C f eq tr x => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hf := f.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have heq := eq.tsubstFastAt_eq s dd td hd hn
        have htr := tr.tsubstFastAt_eq s dd td hd hn
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_quotRec, Tm.tsubst] at hC hf heq htr hx ⊢
        rw [hC, hf, heq, htr, hx]; rfl
    | .cQuot a r => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hr := r.tsubstFastAt_eq s dd (td + 2) hd (Feijoa.Syntax.eq_addk 2 hn)
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cQuot, Tm.tsubst] at ha hr ⊢; rw [ha, hr]; rfl
    | .inlP a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_inlP, Tm.tsubst] at ha ⊢; rw [ha]
    | .inrP b => by
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_inrP, Tm.tsubst] at hb ⊢; rw [hb]
    | .glueP f g c _ => by
        have hf := f.tsubstFastAt_eq s dd td hd hn
        have hg := g.tsubstFastAt_eq s dd td hd hn
        have hc := c.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_glueP, Tm.tsubst] at hf hg hc ⊢; rw [hf, hg, hc]
    | .pushoutRec M fl fr fg x => by
        have hM := M.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hfl := fl.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hfr := fr.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hfg := fg.tsubstFastAt_eq s (dd + 1) (td + 1) (Feijoa.Syntax.eq_addk 1 hd) (Feijoa.Syntax.eq_addk 1 hn)
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_pushoutRec, Tm.tsubst] at hM hfl hfr hfg hx ⊢
        rw [TSub.dshift_liftN, hM, hfl, hfr, hfg, hx]; rfl
    | .cPushout a b c f g => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        have hc := c.tsubstFastAt_eq s dd td hd hn
        have hf := f.tsubstFastAt_eq s dd td hd hn
        have hg := g.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt_cPushout, Tm.tsubst] at ha hb hc hf hg ⊢
        rw [ha, hb, hc, hf, hg]
end

/-- Zero-closure parallel term substitution on types. -/
theorem Ty.tsubstFast_eq {d m n : Nat} (s : FastTSub d m n) (A : Ty d n) :
    A.tsubstFast s = A.tsubst s.toTSub :=
  A.tsubstFastAt_eq s 0 0 rfl rfl

theorem Tm.tsubstFast_eq {d m n : Nat} (s : FastTSub d m n) (t : Tm d n) :
    t.tsubstFast s = t.tsubst s.toTSub :=
  t.tsubstFastAt_eq s 0 0 rfl rfl

theorem Ty.tsubst1Fast_eq {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) :
    A.tsubst1Fast u = A.tsubst1 u := A.tsubstFast_eq (.single u)

theorem Tm.tsubst1Fast_eq {d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) :
    t.tsubst1Fast u = t.tsubst1 u := t.tsubstFast_eq (.single u)

theorem Ty.tsubst2Fast_eq {d n : Nat} (A : Ty d (n + 2)) (u1 u0 : Tm d n) :
    A.tsubst2Fast u1 u0 = A.tsubst2 u1 u0 := A.tsubstFast_eq (.pair2 u1 u0)

theorem Tm.tsubst2Fast_eq {d n : Nat} (t : Tm d (n + 2)) (u1 u0 : Tm d n) :
    t.tsubst2Fast u1 u0 = t.tsubst2 u1 u0 := t.tsubstFast_eq (.pair2 u1 u0)

theorem Tm.tsubst3Fast_eq {d n : Nat} (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) :
    t.tsubst3Fast u2 u1 u0 = t.tsubst3 u2 u1 u0 := t.tsubstFast_eq (.pair3 u2 u1 u0)

theorem TSub.spine_empty {d m : Nat} :
    TSub.spine (d := d) (m := m) (k := 0) #[] rfl = TSub.id := by
  funext x
  simp only [TSub.spine, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Fin.eta, TSub.id]

theorem TSub.spine_single {d m : Nat} (u : Tm d m) :
    TSub.spine (d := d) (m := m) (k := 1) #[u] rfl = TSub.single u := by
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.spine, Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte, Nat.sub_zero,
      TSub.single, Fin.cases_zero]
    rfl
  · simp only [TSub.spine, Fin.val_succ, TSub.single, Fin.cases_succ]
    have hnot : ¬ (j.val + 1 < 1) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

theorem TSub.spine_push {d m k : Nat} (args : Array (Tm d m)) (hlen : args.size = k) (u : Tm d m) :
    TSub.comp (TSub.single u) (TSub.lift (TSub.spine args hlen)) =
      TSub.spine (k := k + 1) (args.push u) (by simp [hlen]) := by
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.lift, Fin.cases_zero, Tm.tsubst, TSub.single,
      TSub.spine, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, Nat.sub_zero, Nat.add_sub_cancel]
    have hlast : (args.push u)[k]'(by simp [hlen]) = u := by
      subst hlen; exact Array.getElem_push_eq
    exact hlast.symm
  · simp only [TSub.comp, TSub.lift, Fin.cases_succ, TSub.spine, Fin.val_succ]
    by_cases hj : j.val < k
    · have hj' : j.val + 1 < k + 1 := by omega
      simp only [hj, hj', ↓reduceDIte]
      have hts : (args[k - 1 - j.val]'(by omega)).tshift.tsubst1 u = args[k - 1 - j.val]'(by omega) :=
        Tm.tsubst1_tshift _ u
      change (args[k - 1 - j.val]'(by omega)).tshift.tsubst1 u = _
      rw [hts]
      have hidx : k + 1 - 1 - (j.val + 1) = k - 1 - j.val := by omega
      simp only [hidx]
      exact (Array.getElem_push_lt (by omega)).symm
    · have hj' : ¬ (j.val + 1 < k + 1) := by omega
      simp only [hj, hj', ↓reduceDIte, Tm.tren, TRen.shift, Tm.tsubst,
        TSub.single, Fin.cases_succ]
      congr 1; apply Fin.ext; dsimp only; omega

theorem Tm.tsubst_spine_empty {d n : Nat} (t : Tm d n) :
    t.tsubst (TSub.spine #[] rfl) = t := by
  rw [TSub.spine_empty, Tm.tsubst_id]

theorem Tm.tsubst_spine_push {d n k : Nat} (args : Array (Tm d n)) (hlen : args.size = k)
    (u : Tm d n) (body : Tm d (n + k + 1)) :
    (body.tsubst (TSub.lift (TSub.spine args hlen))).tsubst1 u =
      body.tsubst (TSub.spine (k := k + 1) (args.push u) (by simp [hlen])) := by
  simp only [Tm.tsubst1, Tm.tsubst_comp, TSub.spine_push]

theorem Ty.tsubst_spine_empty {d n : Nat} (A : Ty d n) :
    A.tsubst (TSub.spine #[] rfl) = A := by
  rw [TSub.spine_empty, Ty.tsubst_id]

theorem Ty.tsubst_spine_push {d n k : Nat} (args : Array (Tm d n)) (hlen : args.size = k)
    (u : Tm d n) (B : Ty d (n + k + 1)) :
    (B.tsubst (TSub.lift (TSub.spine args hlen))).tsubst1 u =
      B.tsubst (TSub.spine (k := k + 1) (args.push u) (by simp [hlen])) := by
  simp only [Ty.tsubst1, Ty.tsubst_comp, TSub.spine_push]

/-- Peel nested `.app` applications into `(head, args)` in left-to-right argument order. -/
theorem mkApps_peelApps {d n : Nat} :
    ∀ (t : Tm d n) (acc : List (Tm d n)),
      mkApps (peelApps t acc).1 (peelApps t acc).2 = mkApps t acc
  | .app f u, acc => mkApps_peelApps f (u :: acc)
  | .binOp .pair _ _, _ | .binOp .cons _ _, _ | .binOp .cSum _ _, _
  | .var _, _ | .const _ _, _ | .leaf _, _ | .unOp _ _, _
  | .cBinder _ _ _, _ | .dim1 _ _ _, _ | .triDim1 _ _ _ _ _, _ | .coeHit _ _ _ _, _
  | .emptyRec _ _, _ | .boolRec _ _ _ _, _ | .natRec _ _ _ _, _ | .sumRec _ _ _ _, _
  | .lam _ _, _ | .plam _, _ | .split _ _ _ _, _ | .com _ _ _ _ _ _, _ | .fhcom _ _ _ _ _ _, _
  | .ann _ _, _ | .cPathP _ _ _, _ | .cGlue _ _ _ _, _ | .glueTm _ _ _ _ _ _, _
  | .unglue _ _ _ _, _ | .listRec _ _ _ _, _ | .loop _, _ | .s1Rec _ _ _ _, _
  | .suspRec _ _ _ _ _, _ | .squash _ _ _, _ | .truncRec _ _ _ _, _ | .idIn _ _, _
  | .idRec _ _ _ _ _, _ | .cId _ _ _, _ | .quotTrunc _ _ _ _ _ _, _
  | .quotRec _ _ _ _ _, _ | .cQuot _ _, _ | .pushoutRec _ _ _ _ _, _
  | .cPushout _ _ _ _ _, _ => rfl

def FastDSub.toDSub {k d : Nat} : FastDSub k d → DSub k d
  | .single r => DSub.single r
  | .wk1 => DSub.wk1
  | .swap01 => DSub.swap01
  | .fn σ => σ

theorem shiftDim_eq {k0 : Nat} (dd : Nat) (r : Dim k0) :
    shiftDim dd r = r.subst (DSub.shiftAt 0 dd (Nat.le_refl _)) := by
  cases dd with
  | zero => simp only [shiftDim, DSub.shiftAt_zero_zero, Dim.subst_id]
  | succ dd => simp only [shiftDim, Dim.dshiftAt_eq]

private def DSub.liftN {k d : Nat} : (dd : Nat) → DSub k d → DSub (k + dd) (d + dd)
  | 0, σ => σ
  | dd + 1, σ => DSub.lift (DSub.liftN dd σ)

private theorem DSub.liftN_apply {k d : Nat} :
    ∀ (dd : Nat) (σ : DSub k d) (i : Fin (d + dd)),
      DSub.liftN dd σ i =
        if h : i.val < dd then .var ⟨i.val, by omega⟩
        else (σ ⟨i.val - dd, by omega⟩).subst (DSub.shiftAt 0 dd (Nat.le_refl _))
  | 0, σ, i => by
      simp only [DSub.liftN, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero,
        DSub.shiftAt_zero_zero, Dim.subst_id, Fin.eta]
  | dd + 1, σ, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [DSub.liftN, DSub.lift, Fin.cases_zero, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
        rfl
      · simp only [DSub.liftN, DSub.lift, Fin.cases_succ, DSub.liftN_apply dd σ j, Fin.val_succ]
        by_cases h : j.val < dd
        · have h' : j.val + 1 < dd + 1 := by omega
          simp only [h, h', ↓reduceDIte, Dim.subst, DSub.shift, Fin.succ]
        · have h' : ¬ (j.val + 1 < dd + 1) := by omega
          simp only [h, h', ↓reduceDIte, Dim.subst_comp, DSub.comp_shift_shiftAt0]
          have hsub : j.val + 1 - (dd + 1) = j.val - dd := by omega
          simp only [hsub]

private theorem FastDSub.applyDim_eq {k0 d0 : Nat} (s : FastDSub k0 d0) (dd : Nat)
    (i : Fin (d0 + dd)) :
    s.applyDim dd rfl i = DSub.liftN dd s.toDSub i := by
  rw [DSub.liftN_apply]
  unfold FastDSub.applyDim
  by_cases hlt : i.val < dd
  · simp only [hlt, ↓reduceDIte]
  · simp only [hlt, ↓reduceDIte]
    cases s with
    | single r =>
        simp only [FastDSub.toDSub, DSub.single, fin_cases_nat]
        by_cases h0 : i.val = dd
        · have hs0 : i.val - dd = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, shiftDim_eq]
        · have hs0 : i.val - dd ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Dim.subst, DSub.shiftAt,
            Nat.not_lt_zero]
          congr 1; apply Fin.ext; dsimp only; omega
    | wk1 =>
        simp only [FastDSub.toDSub, DSub.wk1, fin_cases_nat]
        by_cases h0 : i.val = dd
        · have hs0 : i.val - dd = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Dim.subst, DSub.shiftAt,
            Nat.not_lt_zero]
          congr 1; apply Fin.ext; simp only [Fin.val_zero]; omega
        · have hs0 : i.val - dd ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Dim.subst, DSub.shiftAt,
            Nat.not_lt_zero]
          congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
    | swap01 =>
        simp only [FastDSub.toDSub, DSub.swap01, fin_cases_nat]
        by_cases h0 : i.val = dd
        · have hs0 : i.val - dd = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Dim.subst, DSub.shiftAt,
            Nat.not_lt_zero]
          congr 1; apply Fin.ext; simp only [Fin.val_one]; omega
        · have hs0 : i.val - dd ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte]
          by_cases h1 : i.val = dd + 1
          · have hs1 : i.val - dd - 1 = 0 := by omega
            simp only [hs1, ↓reduceDIte]; simp only [h1, ↓reduceDIte, Dim.subst, DSub.shiftAt,
              Nat.not_lt_zero]
            congr 1; apply Fin.ext; simp only [Fin.val_zero]; omega
          · have hs1 : i.val - dd - 1 ≠ 0 := by omega
            simp only [hs1, ↓reduceDIte]; simp only [h1, ↓reduceDIte, Dim.subst, DSub.shiftAt,
              Nat.not_lt_zero]
            congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
    | fn σ =>
        simp only [FastDSub.toDSub, shiftDim_eq]

/-! The defining equations of the plain dimension substitution, one per case, hold by `rfl` for
    the `Id` instance; proofs unfold `dsubstFastAt` through them. -/

theorem Cof.dsubstFastAt_ceq {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
    {r u : Dim d} :
    Cof.dsubstFastAt s dd hd (.ceq r u) = .ceq (r.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd) := rfl

theorem Cof.dsubstFastAt_cor {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
    {a b : Cof d} :
    Cof.dsubstFastAt s dd hd (.cor a b) = .cor (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd) := rfl

theorem Cof.dsubstFastAt_cand {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
    {a b : Cof d} :
    Cof.dsubstFastAt s dd hd (.cand a b) = .cand (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd) := rfl

theorem Cof.dsubstFastAt_call {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
    {a : Cof (d + 1)} :
    Cof.dsubstFastAt s dd hd (.call a) = .call (a.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) := rfl

theorem Ty.dsubstFastAt_empty {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Ty.dsubstFastAt (n := n) s dd hd .empty =
      .empty := rfl

theorem Ty.dsubstFastAt_unit {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Ty.dsubstFastAt (n := n) s dd hd .unit =
      .unit := rfl

theorem Ty.dsubstFastAt_bool {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Ty.dsubstFastAt (n := n) s dd hd .bool =
      .bool := rfl

theorem Ty.dsubstFastAt_nat {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Ty.dsubstFastAt (n := n) s dd hd .nat =
      .nat := rfl

theorem Ty.dsubstFastAt_sum {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A B} :
    Ty.dsubstFastAt (n := n) s dd hd (.sum A B) =
      .sum (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd) := rfl

theorem Ty.dsubstFastAt_pi {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A B} :
    Ty.dsubstFastAt (n := n) s dd hd (.pi A B) =
      .pi (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd) := rfl

theorem Ty.dsubstFastAt_sigma {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A B} :
    Ty.dsubstFastAt (n := n) s dd hd (.sigma A B) =
      .sigma (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd) := rfl

theorem Ty.dsubstFastAt_pathP {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A a0 a1} :
    Ty.dsubstFastAt (n := n) s dd hd (.pathP A a0 a1) =
      .pathP (A.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd) := rfl

theorem Ty.dsubstFastAt_u {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {l} :
    Ty.dsubstFastAt (n := n) s dd hd (.u l) =
      .u l := rfl

theorem Ty.dsubstFastAt_el {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a} :
    Ty.dsubstFastAt (n := n) s dd hd (.el a) =
      .el (a.dsubstFastAt s dd hd) := rfl

theorem Ty.dsubstFastAt_glue {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {φ T e B} :
    Ty.dsubstFastAt (n := n) s dd hd (.glue φ T e B) =
      .glue (φ.dsubstFastAt s dd hd) (T.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd) := rfl

theorem Ty.dsubstFastAt_list {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A} :
    Ty.dsubstFastAt (n := n) s dd hd (.list A) =
      .list (A.dsubstFastAt s dd hd) := rfl

theorem Ty.dsubstFastAt_s1 {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Ty.dsubstFastAt (n := n) s dd hd .s1 =
      .s1 := rfl

theorem Ty.dsubstFastAt_susp {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A} :
    Ty.dsubstFastAt (n := n) s dd hd (.susp A) =
      .susp (A.dsubstFastAt s dd hd) := rfl

theorem Ty.dsubstFastAt_trunc {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A} :
    Ty.dsubstFastAt (n := n) s dd hd (.trunc A) =
      .trunc (A.dsubstFastAt s dd hd) := rfl

theorem Ty.dsubstFastAt_id {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A a0 a1} :
    Ty.dsubstFastAt (n := n) s dd hd (.id A a0 a1) =
      .id (A.dsubstFastAt s dd hd) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd) := rfl

theorem Ty.dsubstFastAt_quot {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A R} :
    Ty.dsubstFastAt (n := n) s dd hd (.quot A R) =
      .quot (A.dsubstFastAt s dd hd) (R.dsubstFastAt s dd hd) := rfl

theorem Ty.dsubstFastAt_pushout {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A B C f g} :
    Ty.dsubstFastAt (n := n) s dd hd (.pushout A B C f g) =
      .pushout (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd) (C.dsubstFastAt s dd hd) (f.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_var {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {x} :
    Tm.dsubstFastAt (n := n) s dd hd (.var x) =
      .var x := rfl

theorem Tm.dsubstFastAt_const {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {c ls} :
    Tm.dsubstFastAt (n := n) s dd hd (.const c ls) =
      .const c ls := rfl

theorem Tm.dsubstFastAt_emptyRec {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {C t} :
    Tm.dsubstFastAt (n := n) s dd hd (.emptyRec C t) =
      .emptyRec (C.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_tt {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Tm.dsubstFastAt (n := n) s dd hd .tt =
      .tt := rfl

theorem Tm.dsubstFastAt_true {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Tm.dsubstFastAt (n := n) s dd hd .true =
      .true := rfl

theorem Tm.dsubstFastAt_false {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Tm.dsubstFastAt (n := n) s dd hd .false =
      .false := rfl

theorem Tm.dsubstFastAt_boolRec {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {C t u0 u1} :
    Tm.dsubstFastAt (n := n) s dd hd (.boolRec C t u0 u1) =
      .boolRec (C.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd) (u0.dsubstFastAt s dd hd) (u1.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_zero {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Tm.dsubstFastAt (n := n) s dd hd .zero =
      .zero := rfl

theorem Tm.dsubstFastAt_natLit {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {k} :
    Tm.dsubstFastAt (n := n) s dd hd (.natLit k) =
      .natLit k := rfl

theorem Tm.dsubstFastAt_succ {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {t} :
    Tm.dsubstFastAt (n := n) s dd hd (.succ t) =
      .succ (t.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_natRec {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {C z sTerm t} :
    Tm.dsubstFastAt (n := n) s dd hd (.natRec C z sTerm t) =
      .natRec (C.dsubstFastAt s dd hd) (z.dsubstFastAt s dd hd) (sTerm.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_inl {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {t} :
    Tm.dsubstFastAt (n := n) s dd hd (.inl t) =
      .inl (t.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_inr {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {t} :
    Tm.dsubstFastAt (n := n) s dd hd (.inr t) =
      .inr (t.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_sumRec {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {C u v t} :
    Tm.dsubstFastAt (n := n) s dd hd (.sumRec C u v t) =
      .sumRec (C.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd) (v.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_lam {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A t} :
    Tm.dsubstFastAt (n := n) s dd hd (.lam A t) =
      .lam (A.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_app {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {f u} :
    Tm.dsubstFastAt (n := n) s dd hd (.app f u) =
      .app (f.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_pair {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {t u} :
    Tm.dsubstFastAt (n := n) s dd hd (.pair t u) =
      .pair (t.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_fst {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {t} :
    Tm.dsubstFastAt (n := n) s dd hd (.fst t) =
      .fst (t.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_snd {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {t} :
    Tm.dsubstFastAt (n := n) s dd hd (.snd t) =
      .snd (t.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_plam {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {t} :
    Tm.dsubstFastAt (n := n) s dd hd (.plam t) =
      .plam (t.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) := rfl

theorem Tm.dsubstFastAt_papp {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {p r} :
    Tm.dsubstFastAt (n := n) s dd hd (.papp p r) =
      .papp (p.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_abort {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Tm.dsubstFastAt (n := n) s dd hd .abort =
      .abort := rfl

theorem Tm.dsubstFastAt_split {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {φ t ψ u} :
    Tm.dsubstFastAt (n := n) s dd hd (.split φ t ψ u) =
      .split (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd) (ψ.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_com {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A r r' φ t b} :
    Tm.dsubstFastAt (n := n) s dd hd (.com A r r' φ t b) =
      .com (A.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd) (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (b.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_fhcom {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A r r' φ t b} :
    Tm.dsubstFastAt (n := n) s dd hd (.fhcom A r r' φ t b) =
      .fhcom (A.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd) (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (b.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_ann {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {t A} :
    Tm.dsubstFastAt (n := n) s dd hd (.ann t A) =
      .ann (t.dsubstFastAt s dd hd) (A.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cEmpty {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {l} :
    Tm.dsubstFastAt (n := n) s dd hd (.cEmpty l) =
      .cEmpty l := rfl

theorem Tm.dsubstFastAt_cUnit {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {l} :
    Tm.dsubstFastAt (n := n) s dd hd (.cUnit l) =
      .cUnit l := rfl

theorem Tm.dsubstFastAt_cBool {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {l} :
    Tm.dsubstFastAt (n := n) s dd hd (.cBool l) =
      .cBool l := rfl

theorem Tm.dsubstFastAt_cNat {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {l} :
    Tm.dsubstFastAt (n := n) s dd hd (.cNat l) =
      .cNat l := rfl

theorem Tm.dsubstFastAt_cU {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {l j} :
    Tm.dsubstFastAt (n := n) s dd hd (.cU l j) =
      .cU l j := rfl

theorem Tm.dsubstFastAt_cSum {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a b} :
    Tm.dsubstFastAt (n := n) s dd hd (.cSum a b) =
      .cSum (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cPi {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a b} :
    Tm.dsubstFastAt (n := n) s dd hd (.cPi a b) =
      .cPi (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cSigma {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a b} :
    Tm.dsubstFastAt (n := n) s dd hd (.cSigma a b) =
      .cSigma (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cPathP {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a a0 a1} :
    Tm.dsubstFastAt (n := n) s dd hd (.cPathP a a0 a1) =
      .cPathP (a.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cGlue {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {φ t e b} :
    Tm.dsubstFastAt (n := n) s dd hd (.cGlue φ t e b) =
      .cGlue (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_lift {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a} :
    Tm.dsubstFastAt (n := n) s dd hd (.lift a) =
      .lift (a.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_glueTm {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {φ T e B t a} :
    Tm.dsubstFastAt (n := n) s dd hd (.glueTm φ T e B t a) =
      .glueTm (φ.dsubstFastAt s dd hd) (T.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd) (a.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_unglue {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {φ e B g} :
    Tm.dsubstFastAt (n := n) s dd hd (.unglue φ e B g) =
      .unglue (φ.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_nil {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Tm.dsubstFastAt (n := n) s dd hd .nil =
      .nil := rfl

theorem Tm.dsubstFastAt_cons {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {h t} :
    Tm.dsubstFastAt (n := n) s dd hd (.cons h t) =
      .cons (h.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_listRec {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {C z c xs} :
    Tm.dsubstFastAt (n := n) s dd hd (.listRec C z c xs) =
      .listRec (C.dsubstFastAt s dd hd) (z.dsubstFastAt s dd hd) (c.dsubstFastAt s dd hd) (xs.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cList {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a} :
    Tm.dsubstFastAt (n := n) s dd hd (.cList a) =
      .cList (a.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_base {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Tm.dsubstFastAt (n := n) s dd hd .base =
      .base := rfl

theorem Tm.dsubstFastAt_loop {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {r} :
    Tm.dsubstFastAt (n := n) s dd hd (.loop r) =
      .loop (r.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_s1Rec {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {C b l x} :
    Tm.dsubstFastAt (n := n) s dd hd (.s1Rec C b l x) =
      .s1Rec (C.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd) (l.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (x.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cS1 {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {l} :
    Tm.dsubstFastAt (n := n) s dd hd (.cS1 l) =
      .cS1 l := rfl

theorem Tm.dsubstFastAt_north {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Tm.dsubstFastAt (n := n) s dd hd .north =
      .north := rfl

theorem Tm.dsubstFastAt_south {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Tm.dsubstFastAt (n := n) s dd hd .south =
      .south := rfl

theorem Tm.dsubstFastAt_merid {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a r} :
    Tm.dsubstFastAt (n := n) s dd hd (.merid a r) =
      .merid (a.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_suspRec {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {C nTerm sTerm m x} :
    Tm.dsubstFastAt (n := n) s dd hd (.suspRec C nTerm sTerm m x) =
      .suspRec (C.dsubstFastAt s dd hd) (nTerm.dsubstFastAt s dd hd) (sTerm.dsubstFastAt s dd hd) (m.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (x.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_coeHit {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A r r' b} :
    Tm.dsubstFastAt (n := n) s dd hd (.coeHit A r r' b) =
      .coeHit (A.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cSusp {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a} :
    Tm.dsubstFastAt (n := n) s dd hd (.cSusp a) =
      .cSusp (a.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_inTrunc {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a} :
    Tm.dsubstFastAt (n := n) s dd hd (.inTrunc a) =
      .inTrunc (a.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_squash {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {x y r} :
    Tm.dsubstFastAt (n := n) s dd hd (.squash x y r) =
      .squash (x.dsubstFastAt s dd hd) (y.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_truncRec {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {C f sq x} :
    Tm.dsubstFastAt (n := n) s dd hd (.truncRec C f sq x) =
      .truncRec (C.dsubstFastAt s dd hd) (f.dsubstFastAt s dd hd) (sq.dsubstFastAt s dd hd) (x.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cTrunc {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a} :
    Tm.dsubstFastAt (n := n) s dd hd (.cTrunc a) =
      .cTrunc (a.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_idIn {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {φ p} :
    Tm.dsubstFastAt (n := n) s dd hd (.idIn φ p) =
      .idIn (φ.dsubstFastAt s dd hd) (p.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_idRec {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {A a0 C dTerm e} :
    Tm.dsubstFastAt (n := n) s dd hd (.idRec A a0 C dTerm e) =
      .idRec (A.dsubstFastAt s dd hd) (a0.dsubstFastAt s dd hd) (C.dsubstFastAt s dd hd) (dTerm.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cId {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a a0 a1} :
    Tm.dsubstFastAt (n := n) s dd hd (.cId a a0 a1) =
      .cId (a.dsubstFastAt s dd hd) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_quotIn {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a} :
    Tm.dsubstFastAt (n := n) s dd hd (.quotIn a) =
      .quotIn (a.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_quotEq {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a0 a1 rel r} :
    Tm.dsubstFastAt (n := n) s dd hd (.quotEq a0 a1 rel r) =
      .quotEq (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd) (rel.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_quotTrunc {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {x y p q r s'} :
    Tm.dsubstFastAt (n := n) s dd hd (.quotTrunc x y p q r s') =
      .quotTrunc (x.dsubstFastAt s dd hd) (y.dsubstFastAt s dd hd) (p.dsubstFastAt s dd hd) (q.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) (s'.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_quotRec {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {C f eq tr x} :
    Tm.dsubstFastAt (n := n) s dd hd (.quotRec C f eq tr x) =
      .quotRec (C.dsubstFastAt s dd hd) (f.dsubstFastAt s dd hd) (eq.dsubstFastAt s dd hd) (tr.dsubstFastAt s dd hd) (x.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cQuot {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a r} :
    Tm.dsubstFastAt (n := n) s dd hd (.cQuot a r) =
      .cQuot (a.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_inlP {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a} :
    Tm.dsubstFastAt (n := n) s dd hd (.inlP a) =
      .inlP (a.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_inrP {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {b} :
    Tm.dsubstFastAt (n := n) s dd hd (.inrP b) =
      .inrP (b.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_glueP {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {f g c r} :
    Tm.dsubstFastAt (n := n) s dd hd (.glueP f g c r) =
      .glueP (f.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd) (c.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_pushoutRec {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {M fl fr fg x} :
    Tm.dsubstFastAt (n := n) s dd hd (.pushoutRec M fl fr fg x) =
      .pushoutRec (M.dsubstFastAt s dd hd) (fl.dsubstFastAt s dd hd) (fr.dsubstFastAt s dd hd) (fg.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (x.dsubstFastAt s dd hd) := rfl

theorem Tm.dsubstFastAt_cPushout {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) {a b c f g} :
    Tm.dsubstFastAt (n := n) s dd hd (.cPushout a b c f g) =
      .cPushout (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd) (c.dsubstFastAt s dd hd) (f.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd) := rfl

theorem Dim.dsubstFastAt_eq {k0 d0 : Nat} (s : FastDSub k0 d0) (dd : Nat) :
    (r : Dim (d0 + dd)) → r.dsubstFastAt s dd rfl = r.subst (DSub.liftN dd s.toDSub)
  | .zero => rfl
  | .one => rfl
  | .var i => s.applyDim_eq dd i

theorem Cof.dsubstFastAt_eq {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    (φ : Cof d) →
      φ.dsubstFastAt s dd hd =
        match hd with
        | rfl => φ.dsubst (DSub.liftN dd s.toDSub)
  | .ceq r u => by subst hd; simp only [Cof.dsubstFastAt_ceq, Cof.dsubst, Dim.dsubstFastAt_eq]
  | .cor a b => by
      have ha := a.dsubstFastAt_eq s dd hd
      have hb := b.dsubstFastAt_eq s dd hd
      subst hd; dsimp only [Cof.dsubstFastAt_cor, Cof.dsubst] at ha hb ⊢; rw [ha, hb]
  | .cand a b => by
      have ha := a.dsubstFastAt_eq s dd hd
      have hb := b.dsubstFastAt_eq s dd hd
      subst hd; dsimp only [Cof.dsubstFastAt_cand, Cof.dsubst] at ha hb ⊢; rw [ha, hb]
  | .call a => by
      have ha := a.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
      subst hd; dsimp only [Cof.dsubstFastAt_call, Cof.dsubst] at ha ⊢; rw [ha]; rfl

set_option maxHeartbeats 400000 in
mutual
  private theorem Ty.dsubstFastAt_eq {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
      (A : Ty d n) →
        A.dsubstFastAt s dd hd =
          match hd with
          | rfl => A.dsubst (DSub.liftN dd s.toDSub)
    | .empty | .unit | .bool | .nat | .u _ | .s1 => by subst hd; rfl
    | .sum A B => by
        have hA := A.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_sum, Ty.dsubst] at hA hB ⊢; rw [hA, hB]
    | .pi A B => by
        have hA := A.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_pi, Ty.dsubst] at hA hB ⊢; rw [hA, hB]
    | .sigma A B => by
        have hA := A.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_sigma, Ty.dsubst] at hA hB ⊢; rw [hA, hB]
    | .pathP A a0 a1 => by
        have hA := A.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have h0 := a0.dsubstFastAt_eq s dd hd
        have h1 := a1.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_pathP, Ty.dsubst] at hA h0 h1 ⊢; rw [hA, h0, h1]; rfl
    | .el a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_el, Ty.dsubst] at ha ⊢; rw [ha]
    | .glue φ T e B => by
        have hT := T.dsubstFastAt_eq s dd hd
        have he := e.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_glue, Ty.dsubst] at hT he hB ⊢
        rw [φ.dsubstFastAt_eq s dd rfl, hT, he, hB]
    | .list A => by
        have hA := A.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_list, Ty.dsubst] at hA ⊢; rw [hA]
    | .susp A => by
        have hA := A.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_susp, Ty.dsubst] at hA ⊢; rw [hA]
    | .trunc A => by
        have hA := A.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_trunc, Ty.dsubst] at hA ⊢; rw [hA]
    | .id A a0 a1 => by
        have hA := A.dsubstFastAt_eq s dd hd
        have h0 := a0.dsubstFastAt_eq s dd hd
        have h1 := a1.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_id, Ty.dsubst] at hA h0 h1 ⊢; rw [hA, h0, h1]
    | .quot A R => by
        have hA := A.dsubstFastAt_eq s dd hd
        have hR := R.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_quot, Ty.dsubst] at hA hR ⊢; rw [hA, hR]
    | .pushout A B C f g => by
        have hA := A.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        have hC := C.dsubstFastAt_eq s dd hd
        have hf := f.dsubstFastAt_eq s dd hd
        have hg := g.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt_pushout, Ty.dsubst] at hA hB hC hf hg ⊢; rw [hA, hB, hC, hf, hg]

  private theorem Tm.dsubstFastAt_eq {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
      (t : Tm d n) →
        t.dsubstFastAt s dd hd =
          match hd with
          | rfl => t.dsubst (DSub.liftN dd s.toDSub)
    | .var _ | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .abort
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .nil | .base | .cS1 _
    | .north | .south => by subst hd; rfl
    | .emptyRec C t => by
        have hC := C.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_emptyRec, Tm.dsubst] at hC ht ⊢; rw [hC, ht]
    | .boolRec C t u0 u1 => by
        have hC := C.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        have h0 := u0.dsubstFastAt_eq s dd hd
        have h1 := u1.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_boolRec, Tm.dsubst] at hC ht h0 h1 ⊢; rw [hC, ht, h0, h1]
    | .succ t => by
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_succ, Tm.dsubst] at ht ⊢; rw [ht]
    | .natRec C z sTerm t => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hz := z.dsubstFastAt_eq s dd hd
        have hs := sTerm.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_natRec, Tm.dsubst] at hC hz hs ht ⊢; rw [hC, hz, hs, ht]
    | .inl t => by
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_inl, Tm.dsubst] at ht ⊢; rw [ht]
    | .inr t => by
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_inr, Tm.dsubst] at ht ⊢; rw [ht]
    | .sumRec C u v t => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hu := u.dsubstFastAt_eq s dd hd
        have hv := v.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_sumRec, Tm.dsubst] at hC hu hv ht ⊢; rw [hC, hu, hv, ht]
    | .lam A t => by
        have hA := A.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_lam, Tm.dsubst] at hA ht ⊢; rw [hA, ht]
    | .app f u => by
        have hf := f.dsubstFastAt_eq s dd hd
        have hu := u.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_app, Tm.dsubst] at hf hu ⊢; rw [hf, hu]
    | .pair t u => by
        have ht := t.dsubstFastAt_eq s dd hd
        have hu := u.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_pair, Tm.dsubst] at ht hu ⊢; rw [ht, hu]
    | .fst t => by
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_fst, Tm.dsubst] at ht ⊢; rw [ht]
    | .snd t => by
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_snd, Tm.dsubst] at ht ⊢; rw [ht]
    | .plam t => by
        have ht := t.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        subst hd; dsimp only [Tm.dsubstFastAt_plam, Tm.dsubst] at ht ⊢; rw [ht]; rfl
    | .papp p r => by
        have hp := p.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_papp, Tm.dsubst] at hp ⊢; rw [r.dsubstFastAt_eq s dd, hp]
    | .split φ t ψ u => by
        have ht := t.dsubstFastAt_eq s dd hd
        have hu := u.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_split, Tm.dsubst] at ht hu ⊢
        rw [φ.dsubstFastAt_eq s dd rfl, ψ.dsubstFastAt_eq s dd rfl, ht, hu]
    | .com A r r' φ t b => by
        have hA := A.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have ht := t.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_com, Tm.dsubst] at hA ht hb ⊢
        rw [r.dsubstFastAt_eq s dd, r'.dsubstFastAt_eq s dd, φ.dsubstFastAt_eq s dd rfl, hA, ht, hb]; rfl
    | .fhcom A r r' φ t b => by
        have hA := A.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_fhcom, Tm.dsubst] at hA ht hb ⊢
        rw [r.dsubstFastAt_eq s dd, r'.dsubstFastAt_eq s dd, φ.dsubstFastAt_eq s dd rfl, hA, ht, hb]; rfl
    | .ann t A => by
        have ht := t.dsubstFastAt_eq s dd hd
        have hA := A.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_ann, Tm.dsubst] at ht hA ⊢; rw [ht, hA]
    | .cSum a b => by
        have ha := a.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cSum, Tm.dsubst] at ha hb ⊢; rw [ha, hb]
    | .cPi a b => by
        have ha := a.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cPi, Tm.dsubst] at ha hb ⊢; rw [ha, hb]
    | .cSigma a b => by
        have ha := a.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cSigma, Tm.dsubst] at ha hb ⊢; rw [ha, hb]
    | .cPathP a a0 a1 => by
        have ha := a.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have h0 := a0.dsubstFastAt_eq s dd hd
        have h1 := a1.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cPathP, Tm.dsubst] at ha h0 h1 ⊢; rw [ha, h0, h1]; rfl
    | .cGlue φ t e b => by
        have ht := t.dsubstFastAt_eq s dd hd
        have he := e.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cGlue, Tm.dsubst] at ht he hb ⊢
        rw [φ.dsubstFastAt_eq s dd rfl, ht, he, hb]
    | .lift a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_lift, Tm.dsubst] at ha ⊢; rw [ha]
    | .glueTm φ T e B t a => by
        have hT := T.dsubstFastAt_eq s dd hd
        have he := e.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_glueTm, Tm.dsubst] at hT he hB ht ha ⊢
        rw [φ.dsubstFastAt_eq s dd rfl, hT, he, hB, ht, ha]
    | .unglue φ e B g => by
        have he := e.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        have hg := g.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_unglue, Tm.dsubst] at he hB hg ⊢
        rw [φ.dsubstFastAt_eq s dd rfl, he, hB, hg]
    | .cons h t => by
        have hh := h.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cons, Tm.dsubst] at hh ht ⊢; rw [hh, ht]
    | .listRec C z c xs => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hz := z.dsubstFastAt_eq s dd hd
        have hc := c.dsubstFastAt_eq s dd hd
        have hxs := xs.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_listRec, Tm.dsubst] at hC hz hc hxs ⊢; rw [hC, hz, hc, hxs]
    | .cList a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cList, Tm.dsubst] at ha ⊢; rw [ha]
    | .loop r => by
        subst hd; dsimp only [Tm.dsubstFastAt_loop, Tm.dsubst]; rw [r.dsubstFastAt_eq s dd]
    | .s1Rec C b l x => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        have hl := l.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_s1Rec, Tm.dsubst] at hC hb hl hx ⊢; rw [hC, hb, hl, hx]; rfl
    | .merid a r => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_merid, Tm.dsubst] at ha ⊢; rw [r.dsubstFastAt_eq s dd, ha]
    | .suspRec C nTerm sTerm m x => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hnT := nTerm.dsubstFastAt_eq s dd hd
        have hsT := sTerm.dsubstFastAt_eq s dd hd
        have hm := m.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_suspRec, Tm.dsubst] at hC hnT hsT hm hx ⊢; rw [hC, hnT, hsT, hm, hx]; rfl
    | .coeHit A r r' b => by
        have hA := A.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_coeHit, Tm.dsubst] at hA hb ⊢
        rw [r.dsubstFastAt_eq s dd, r'.dsubstFastAt_eq s dd, hA, hb]; rfl
    | .cSusp a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cSusp, Tm.dsubst] at ha ⊢; rw [ha]
    | .inTrunc a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_inTrunc, Tm.dsubst] at ha ⊢; rw [ha]
    | .squash x y r => by
        have hx := x.dsubstFastAt_eq s dd hd
        have hy := y.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_squash, Tm.dsubst] at hx hy ⊢; rw [r.dsubstFastAt_eq s dd, hx, hy]
    | .truncRec C f sq x => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hf := f.dsubstFastAt_eq s dd hd
        have hsq := sq.dsubstFastAt_eq s dd hd
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_truncRec, Tm.dsubst] at hC hf hsq hx ⊢; rw [hC, hf, hsq, hx]
    | .cTrunc a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cTrunc, Tm.dsubst] at ha ⊢; rw [ha]
    | .idIn φ p => by
        have hp := p.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_idIn, Tm.dsubst] at hp ⊢; rw [φ.dsubstFastAt_eq s dd rfl, hp]
    | .idRec A a0 C dTerm e => by
        have hA := A.dsubstFastAt_eq s dd hd
        have h0 := a0.dsubstFastAt_eq s dd hd
        have hC := C.dsubstFastAt_eq s dd hd
        have hdT := dTerm.dsubstFastAt_eq s dd hd
        have he := e.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_idRec, Tm.dsubst] at hA h0 hC hdT he ⊢; rw [hA, h0, hC, hdT, he]
    | .cId a a0 a1 => by
        have ha := a.dsubstFastAt_eq s dd hd
        have h0 := a0.dsubstFastAt_eq s dd hd
        have h1 := a1.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cId, Tm.dsubst] at ha h0 h1 ⊢; rw [ha, h0, h1]
    | .quotIn a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_quotIn, Tm.dsubst] at ha ⊢; rw [ha]
    | .quotEq a0 a1 rel r => by
        have h0 := a0.dsubstFastAt_eq s dd hd
        have h1 := a1.dsubstFastAt_eq s dd hd
        have hr := rel.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_quotEq, Tm.dsubst] at h0 h1 hr ⊢; rw [r.dsubstFastAt_eq s dd, h0, h1, hr]
    | .quotTrunc x y p q r s' => by
        have hx := x.dsubstFastAt_eq s dd hd
        have hy := y.dsubstFastAt_eq s dd hd
        have hp := p.dsubstFastAt_eq s dd hd
        have hq := q.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_quotTrunc, Tm.dsubst] at hx hy hp hq ⊢
        rw [r.dsubstFastAt_eq s dd, s'.dsubstFastAt_eq s dd, hx, hy, hp, hq]
    | .quotRec C f eq tr x => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hf := f.dsubstFastAt_eq s dd hd
        have heq := eq.dsubstFastAt_eq s dd hd
        have htr := tr.dsubstFastAt_eq s dd hd
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_quotRec, Tm.dsubst] at hC hf heq htr hx ⊢; rw [hC, hf, heq, htr, hx]
    | .cQuot a r => by
        have ha := a.dsubstFastAt_eq s dd hd
        have hr := r.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cQuot, Tm.dsubst] at ha hr ⊢; rw [ha, hr]
    | .inlP a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_inlP, Tm.dsubst] at ha ⊢; rw [ha]
    | .inrP b => by
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_inrP, Tm.dsubst] at hb ⊢; rw [hb]
    | .glueP f g c r => by
        have hf := f.dsubstFastAt_eq s dd hd
        have hg := g.dsubstFastAt_eq s dd hd
        have hc := c.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_glueP, Tm.dsubst] at hf hg hc ⊢; rw [r.dsubstFastAt_eq s dd, hf, hg, hc]
    | .pushoutRec M fl fr fg x => by
        have hM := M.dsubstFastAt_eq s dd hd
        have hfl := fl.dsubstFastAt_eq s dd hd
        have hfr := fr.dsubstFastAt_eq s dd hd
        have hfg := fg.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_pushoutRec, Tm.dsubst] at hM hfl hfr hfg hx ⊢
        rw [hM, hfl, hfr, hfg, hx]; rfl
    | .cPushout a b c f g => by
        have ha := a.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        have hc := c.dsubstFastAt_eq s dd hd
        have hf := f.dsubstFastAt_eq s dd hd
        have hg := g.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt_cPushout, Tm.dsubst] at ha hb hc hf hg ⊢; rw [ha, hb, hc, hf, hg]
end

theorem Ty.dsubstFast_eq {k d n : Nat} (s : FastDSub k d) (A : Ty d n) :
    A.dsubstFast s = A.dsubst s.toDSub :=
  A.dsubstFastAt_eq s 0 rfl

theorem Tm.dsubstFast_eq {k d n : Nat} (s : FastDSub k d) (t : Tm d n) :
    t.dsubstFast s = t.dsubst s.toDSub :=
  t.dsubstFastAt_eq s 0 rfl

theorem Ctx.dsubstFast_eq {k d : Nat} (s : FastDSub k d) :
    ∀ {n : Nat} (Γ : Ctx d n), Γ.dsubstFast s = Γ.dsubst s.toDSub
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
      simp only [Ctx.dsubstFast, Ctx.dsubst, Ty.dsubstFast_eq, Ctx.dsubstFast_eq s Γ]

theorem Ty.dsubst1Fast_eq {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    A.dsubst1Fast r = A.dsubst1 r := A.dsubstFast_eq (.single r)

theorem Tm.dsubst1Fast_eq {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) :
    t.dsubst1Fast r = t.dsubst1 r := t.dsubstFast_eq (.single r)

/-! ## 5. Zero-Closure Shorthands for the HIT & Cubical Reducts (issues #124/#125) -/

theorem Dim.dshiftFast_eq {d : Nat} (r : Dim d) : r.dshiftFast = r.dshift := by
  simp only [Dim.dshiftFast, Dim.dshiftAt_eq, DSub.shiftAt_zero_one, Dim.dshift]

theorem Cof.dshiftFast_eq {d : Nat} (a : Cof d) : a.dshiftFast = a.dshift := by
  simp only [Cof.dshiftFast, Cof.dshiftAt_eq, DSub.shiftAt_zero_one, Cof.dshift]

theorem Cof.dsubst1Fast_eq {d : Nat} (a : Cof (d + 1)) (r : Dim d) :
    a.dsubst1Fast r = Cof.dsubst1 r a := by
  simp only [Cof.dsubst1Fast, Cof.dsubstFastAt_eq]; rfl

theorem FaceCtx.dshiftFast_eq {d : Nat} : (Φ : FaceCtx d) → Φ.dshiftFast = Φ.dshift
  | [] => rfl
  | a :: Φ => by
      simp only [FaceCtx.dshiftFast, FaceCtx.dshift, List.map, Cof.dshiftFast_eq,
        FaceCtx.dshiftFast_eq Φ]

theorem Ty.dwk1Fast_eq {d n : Nat} (A : Ty (d + 1) n) : A.dwk1Fast = A.dsubst DSub.wk1 :=
  A.dsubstFast_eq .wk1

theorem Tm.dwk1Fast_eq {d n : Nat} (t : Tm (d + 1) n) : t.dwk1Fast = t.dsubst DSub.wk1 :=
  t.dsubstFast_eq .wk1

theorem Ty.dswap01Fast_eq {d n : Nat} (A : Ty (d + 2) n) : A.dswap01Fast = A.dsubst DSub.swap01 :=
  A.dsubstFast_eq .swap01

/-- Every `head` instance the reducts use is the declarative substitution or renaming it replaces. -/
theorem TSub.head_truncSquash {d n : Nat} :
    TSub.head (d := d + 1) (n := n) 3 (.squash (.var 3) (.var 2) (.var 0)) = TSub.truncSquash := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.head, TSub.truncSquash, Fin.cases_succ]; congr 1

theorem TSub.head_quotEqSub {d n : Nat} :
    TSub.head (d := d + 1) (n := n) 2 (.quotEq (.var 2) (.var 1) (.var 0) (.var 0)) =
      TSub.quotEqSub := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.head, TSub.quotEqSub, Fin.cases_succ]; congr 1

theorem TSub.head_quotSetP {d n : Nat} :
    TSub.head (d := d + 1) (n := n) 5 (.papp (.var 3) (.var 0)) = TSub.quotSetP := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.head, TSub.quotSetP, Fin.cases_succ]; congr 1

theorem TSub.head_quotSetQ {d n : Nat} :
    TSub.head (d := d + 1) (n := n) 6 (.papp (.var 3) (.var 0)) = TSub.quotSetQ := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.head, TSub.quotSetQ, Fin.cases_succ]; congr 1

theorem TSub.head_quotTruncSub {d n : Nat} :
    TSub.head (d := d + 2) (n := n) 7
        (.quotTrunc (.var 7) (.var 6) (.var 5) (.var 4) (.var 1) (.var 0)) =
      TSub.quotTruncSub := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.head, TSub.quotTruncSub, Fin.cases_succ]; congr 1

theorem TSub.head_quotEqL {d n : Nat} :
    TSub.head (d := d) (n := n) 2 (.var 2) = TSub.ofRen TRen.quotEqL := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.head, TSub.ofRen, TRen.quotEqL, Fin.cases_succ]; congr 1

theorem TSub.head_quotEqR {d n : Nat} :
    TSub.head (d := d) (n := n) 2 (.var 1) = TSub.ofRen TRen.quotEqR := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.head, TSub.ofRen, TRen.quotEqR, Fin.cases_succ]; congr 1

theorem TSub.head_quotSetX {d n : Nat} :
    TSub.head (d := d) (n := n) 3 (.var 3) = TSub.ofRen TRen.quotSetX := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.head, TSub.ofRen, TRen.quotSetX, Fin.cases_succ]; congr 1

theorem TSub.head_quotSetY {d n : Nat} :
    TSub.head (d := d) (n := n) 4 (.var 3) = TSub.ofRen TRen.quotSetY := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.head, TSub.ofRen, TRen.quotSetY, Fin.cases_succ]; congr 1

theorem TRen.shiftAt_lift_shift {n : Nat} :
    TRen.shiftAt (n := n + 1) (n' := n + 2) 1 1 (Nat.le_refl _) = TRen.lift TRen.shift := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TRen.shiftAt, TRen.lift, TRen.shift, Fin.cases_succ, Fin.val_succ]
  have : ¬ (j.val + 1 < 1) := by omega
  simp only [this, ↓reduceDIte]; apply Fin.ext; simp only [Fin.val_succ]

theorem TRen.shiftAt_shift2 {n : Nat} :
    TRen.shiftAt (n := n) (n' := n + 2) 0 2 (Nat.le_refl _) = TRen.shift2 := by
  funext x; simp only [TRen.shiftAt, Nat.not_lt_zero, ↓reduceDIte, TRen.shift2]
  apply Fin.ext; simp only [Fin.val_succ]

theorem TRen.shiftAt_shift3 {n : Nat} :
    TRen.shiftAt (n := n) (n' := n + 3) 0 3 (Nat.le_refl _) = TRen.shift3 := by
  funext x; simp only [TRen.shiftAt, Nat.not_lt_zero, ↓reduceDIte, TRen.shift3]
  apply Fin.ext; simp only [Fin.val_succ]

end Feijoa.Syntax


/-- Rewrite all `*Fast` substitution, shift, and context-lookup operations to their declarative
    `Feijoa.Syntax.Subst` counterparts in one step without maintaining per-site rewrite lists. -/
macro "unfold_fast" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [
      Feijoa.Syntax.Ty.tshiftFast_eq, Feijoa.Syntax.Tm.tshiftFast_eq,
      Feijoa.Syntax.Ty.dshiftFast_eq, Feijoa.Syntax.Tm.dshiftFast_eq,
      Feijoa.Syntax.Ty.closedShiftFast_eq, Feijoa.Syntax.Tm.closedShiftFast_eq,
      Feijoa.Syntax.Ty.listMotiveFast_eq, Feijoa.Syntax.Ctx.lookupFast_eq,
      Feijoa.Syntax.Ctx.dshiftFast_eq,
      Feijoa.Syntax.Ty.tsubstFast_eq, Feijoa.Syntax.Tm.tsubstFast_eq,
      Feijoa.Syntax.FastTSub.toTSub,
      Feijoa.Syntax.Ty.dsubstFast_eq, Feijoa.Syntax.Tm.dsubstFast_eq,
      Feijoa.Syntax.Ctx.dsubstFast_eq, Feijoa.Syntax.FastDSub.toDSub,
      Feijoa.Syntax.Dim.dshiftFast_eq, Feijoa.Syntax.Cof.dshiftFast_eq,
      Feijoa.Syntax.Cof.dsubst1Fast_eq, Feijoa.Syntax.FaceCtx.dshiftFast_eq] $[$loc]?)
