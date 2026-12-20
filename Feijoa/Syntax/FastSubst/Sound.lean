module

public import Feijoa.Syntax.SubstLaws
public import Feijoa.Syntax.FastSubst.Defs

@[expose] public section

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

theorem Cof.dshiftAt_call {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {a} :
    Cof.dshiftAt (d := d) dcut ddelta hd (.call a) = .call (a.dshiftAt (dcut + 1) ddelta (by omega)) :=
  rfl

theorem Cof.dshiftAt_eq {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') :
    (φ : Cof d) → φ.dshiftAt dcut ddelta hd = φ.dsubst (DSub.shiftAt dcut ddelta hd)
  | .ceq r s => by simp only [Cof.dshiftAt, Cof.dsubst, Dim.dshiftAt_eq]
  | .cor a b => by simp only [Cof.dshiftAt, Cof.dsubst, a.dshiftAt_eq, b.dshiftAt_eq]
  | .cand a b => by simp only [Cof.dshiftAt, Cof.dsubst, a.dshiftAt_eq, b.dshiftAt_eq]
  | .call a => by
      simp only [Cof.dshiftAt_call, Cof.dsubst, DSub.shiftAt_lift]
      exact congrArg Cof.call (a.dshiftAt_eq (dcut + 1) ddelta (by omega))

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
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn, B.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .pi A B => by
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [TRen.shiftAt_lift, A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          B.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn)]
    | .sigma A B => by
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [TRen.shiftAt_lift, A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          B.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn)]
    | .pathP A a0 a1 => by
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [DSub.shiftAt_lift, A.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          a0.shiftDT_eq dcut ddelta hd tcut tdelta hn, a1.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .u _ => rfl
    | .el a => by
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .glue φ T e B => by
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [Cof.dshiftAt_eq, T.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          e.shiftDT_eq dcut ddelta hd tcut tdelta hn, B.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .list A => by
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .s1 => rfl
    | .susp A => by
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .trunc A => by
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .id A a0 a1 => by
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          a0.shiftDT_eq dcut ddelta hd tcut tdelta hn, a1.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .quot A R => by
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [TRen.shiftAt_lift2, A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          R.shiftDT_eq dcut ddelta hd (tcut + 2) tdelta (le_addk 2 hn)]
    | .pushout A B C f g => by
        dsimp only [Ty.shiftDT, Ty.dsubst, Ty.tren]
        rw [A.shiftDT_eq dcut ddelta hd tcut tdelta hn, B.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          C.shiftDT_eq dcut ddelta hd tcut tdelta hn, f.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          g.shiftDT_eq dcut ddelta hd tcut tdelta hn]

  theorem Tm.shiftDT_eq {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
      (t : Tm d n) →
        t.shiftDT dcut ddelta hd tcut tdelta hn =
          (t.dsubst (DSub.shiftAt dcut ddelta hd)).tren (TRen.shiftAt tcut tdelta hn)
    | .var x => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren, TRen.shiftAt]
        split <;> rfl
    | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .abort
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .nil | .base | .cS1 _
    | .north | .south => rfl
    | .emptyRec C t => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .boolRec C t u0 u1 => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          u0.shiftDT_eq dcut ddelta hd tcut tdelta hn, u1.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .succ t => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .natRec C z s t => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, TRen.shiftAt_lift2,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          z.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          s.shiftDT_eq dcut ddelta hd (tcut + 2) tdelta (le_addk 2 hn),
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .inl t => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .inr t => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .sumRec C u v t => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          u.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          v.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .lam A t => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          t.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn)]
    | .app f u => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [f.shiftDT_eq dcut ddelta hd tcut tdelta hn, u.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .pair t u => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn, u.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .fst t => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .snd t => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .plam t => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, t.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn]
    | .papp p r => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, p.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .split φ t ψ u => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [Cof.dshiftAt_eq, Cof.dshiftAt_eq,
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn, u.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .com A r r' φ t b => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, Dim.dshiftAt_eq, Dim.dshiftAt_eq, Cof.dshiftAt_eq,
          A.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          t.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .fhcom A r r' φ t b => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, Dim.dshiftAt_eq, Dim.dshiftAt_eq, Cof.dshiftAt_eq,
          A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          t.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .ann t A => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [t.shiftDT_eq dcut ddelta hd tcut tdelta hn, A.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cSum a b => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn, b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cPi a b => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, a.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          b.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn)]
    | .cSigma a b => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, a.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          b.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn)]
    | .cPathP a a0 a1 => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, a.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          a0.shiftDT_eq dcut ddelta hd tcut tdelta hn, a1.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cGlue φ t e b => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [Cof.dshiftAt_eq, t.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          e.shiftDT_eq dcut ddelta hd tcut tdelta hn, b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .lift a => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .glueTm φ T e B t a => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [Cof.dshiftAt_eq, T.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          e.shiftDT_eq dcut ddelta hd tcut tdelta hn, B.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          t.shiftDT_eq dcut ddelta hd tcut tdelta hn, a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .unglue φ e B g => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [Cof.dshiftAt_eq, e.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          B.shiftDT_eq dcut ddelta hd tcut tdelta hn, g.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cons h t => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [h.shiftDT_eq dcut ddelta hd tcut tdelta hn, t.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .listRec C z c xs => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift, TRen.shiftAt_lift3,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          z.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          c.shiftDT_eq dcut ddelta hd (tcut + 3) tdelta (le_addk 3 hn),
          xs.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cList a => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .loop r => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [Dim.dshiftAt_eq]
    | .s1Rec C b l x => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, TRen.shiftAt_lift,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          b.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          l.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          x.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .merid a r => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .suspRec C nTerm sTerm m x => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, TRen.shiftAt_lift,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          nTerm.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          sTerm.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          m.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) (tcut + 1) tdelta (le_addk 1 hn),
          x.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .coeHit A r r' b => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, Dim.dshiftAt_eq, Dim.dshiftAt_eq,
          A.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) tcut tdelta hn,
          b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cSusp a => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .inTrunc a => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .squash x y r => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, x.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          y.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .truncRec C f sq x => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          f.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          sq.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          x.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cTrunc a => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .idIn φ p => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [Cof.dshiftAt_eq, p.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .idRec A a0 C dTerm e => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift2,
          A.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          a0.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          C.shiftDT_eq dcut ddelta hd (tcut + 2) tdelta (le_addk 2 hn),
          dTerm.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          e.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cId a a0 a1 => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          a0.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          a1.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .quotIn a => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .quotEq a0 a1 rel r => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, a0.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          a1.shiftDT_eq dcut ddelta hd tcut tdelta hn, rel.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .quotTrunc x y p q r s => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, Dim.dshiftAt_eq, x.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          y.shiftDT_eq dcut ddelta hd tcut tdelta hn, p.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          q.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .quotRec C f eq tr x => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift,
          C.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          f.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          eq.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          tr.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          x.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cQuot a r => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [TRen.shiftAt_lift2, a.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          r.shiftDT_eq dcut ddelta hd (tcut + 2) tdelta (le_addk 2 hn)]
    | .inlP a => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [a.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .inrP b => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]; rw [b.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .glueP f g c r => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [Dim.dshiftAt_eq, f.shiftDT_eq dcut ddelta hd tcut tdelta hn,
          g.shiftDT_eq dcut ddelta hd tcut tdelta hn, c.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .pushoutRec M fl fr fg x => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
        rw [DSub.shiftAt_lift, TRen.shiftAt_lift,
          M.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          fl.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          fr.shiftDT_eq dcut ddelta hd (tcut + 1) tdelta (le_addk 1 hn),
          fg.shiftDT_eq (dcut + 1) ddelta (le_addk 1 hd) (tcut + 1) tdelta (le_addk 1 hn),
          x.shiftDT_eq dcut ddelta hd tcut tdelta hn]
    | .cPushout a b c f g => by
        dsimp only [Tm.shiftDT, Tm.dsubst, Tm.tren]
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

/-! The cases of `shiftTerm`, by `rfl`. -/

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
  unfold FastTSub.applyVar
  by_cases hlt : x.val < td
  · simp only [hlt, ↓reduceDIte]
  · simp only [hlt, ↓reduceDIte, TSub.dshiftN_apply]
    cases s with
    | single u =>
        simp only [FastTSub.toTSub, TSub.single, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, shiftTerm_eq]
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero]
          congr 1; apply Fin.ext; dsimp only; omega
    | pair2 u1 u0 =>
        simp only [FastTSub.toTSub, TSub.pair2, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, shiftTerm_eq]
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte]
          by_cases h1 : x.val = td + 1
          · have hs1 : x.val - td - 1 = 0 := by omega
            simp only [hs1, ↓reduceDIte]; simp only [h1, ↓reduceDIte, shiftTerm_eq]
          · have hs1 : x.val - td - 1 ≠ 0 := by omega
            simp only [hs1, ↓reduceDIte]; simp only [h1, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
              Nat.not_lt_zero]
            congr 1; apply Fin.ext; dsimp only; omega
    | pair3 u2 u1 u0 =>
        simp only [FastTSub.toTSub, TSub.pair3, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, shiftTerm_eq]
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte]
          by_cases h1 : x.val = td + 1
          · have hs1 : x.val - td - 1 = 0 := by omega
            simp only [hs1, ↓reduceDIte]; simp only [h1, ↓reduceDIte, shiftTerm_eq]
          · have hs1 : x.val - td - 1 ≠ 0 := by omega
            simp only [hs1, ↓reduceDIte]; simp only [h1, ↓reduceDIte]
            by_cases h2 : x.val = td + 2
            · have hs2 : x.val - td - 1 - 1 = 0 := by omega
              simp only [hs2, ↓reduceDIte]; simp only [h2, ↓reduceDIte, shiftTerm_eq]
            · have hs2 : x.val - td - 1 - 1 ≠ 0 := by omega
              simp only [hs2, ↓reduceDIte]; simp only [h2, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
                Nat.not_lt_zero]
              congr 1; apply Fin.ext; dsimp only; omega
    | replace0 u =>
        simp only [FastTSub.toTSub, TSub.replace0, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, shiftTerm_eq]
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | natStep =>
        simp only [FastTSub.toTSub, TSub.natStep, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero]
          congr 2; apply Fin.ext; change td + 1 = 1 % (_ + 2) + td; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | listStep =>
        simp only [FastTSub.toTSub, TSub.listStep, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero]
          congr 1
          · congr 1; apply Fin.ext; change td + 2 = 2 % (_ + 3) + td; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · congr 1; apply Fin.ext; change td + 1 = 1 % (_ + 3) + td; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | inlSub =>
        simp only [FastTSub.toTSub, TSub.inlSub, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_zero]
          congr 2; apply Fin.ext; dsimp only; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | inrSub =>
        simp only [FastTSub.toTSub, TSub.inrSub, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_zero]
          congr 2; apply Fin.ext; dsimp only; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | suspMerid =>
        simp only [FastTSub.toTSub, TSub.suspMerid, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Dim.subst, DSub.shiftAt, Nat.not_lt_zero, Fin.val_zero]
          congr 1
          · congr 1; apply Fin.ext; dsimp only; omega
          · congr 1; apply Fin.ext; dsimp only; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | inTruncSub =>
        simp only [FastTSub.toTSub, TSub.inTruncSub, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_zero]
          congr 2; apply Fin.ext; dsimp only; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | quotInSub =>
        simp only [FastTSub.toTSub, TSub.quotInSub, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_zero]
          congr 2; apply Fin.ext; dsimp only; omega
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
    | head k u =>
        simp only [FastTSub.toTSub, TSub.head, fin_cases_nat]
        by_cases h0 : x.val = td
        · have hs0 : x.val - td = 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, shiftTerm_eq]
        · have hs0 : x.val - td ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte]; simp only [h0, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt,
            Nat.not_lt_zero]
          congr 1; apply Fin.ext; dsimp only; omega
    | spine args hlen =>
        subst hlen
        simp only [FastTSub.toTSub, TSub.spine]
        by_cases hsp : x.val < td + args.size
        · have hsub : x.val - td < args.size := by omega
          simp only [hsp, hsub, ↓reduceDIte, shiftTerm_eq]
          have hidx : td + args.size - 1 - x.val = args.size - 1 - (x.val - td) := by omega
          simp only [hidx]
        · have hsub : ¬ (x.val - td < args.size) := by omega
          simp only [hsp, hsub, ↓reduceDIte, Tm.dsubst, Tm.tren, TRen.shiftAt, Nat.not_lt_zero]
          congr 1; apply Fin.ext; dsimp only; omega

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
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA hB ⊢; rw [hA, hB]
    | .pi A B => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA hB ⊢; rw [hA, hB]; rfl
    | .sigma A B => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA hB ⊢; rw [hA, hB]; rfl
    | .pathP A a0 a1 => by
        have hA := A.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have h1 := a1.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA h0 h1 ⊢
        rw [TSub.dshift_liftN, hA, h0, h1]; rfl
    | .el a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at ha ⊢; rw [ha]
    | .glue _ T e B => by
        have hT := T.tsubstFastAt_eq s dd td hd hn
        have he := e.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hT he hB ⊢; rw [hT, he, hB]
    | .list A => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA ⊢; rw [hA]
    | .susp A => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA ⊢; rw [hA]
    | .trunc A => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA ⊢; rw [hA]
    | .id A a0 a1 => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have h1 := a1.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA h0 h1 ⊢; rw [hA, h0, h1]
    | .quot A R => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have hR := R.tsubstFastAt_eq s dd (td + 2) hd (Feijoa.Syntax.eq_addk 2 hn)
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA hR ⊢; rw [hA, hR]; rfl
    | .pushout A B C f g => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd td hd hn
        have hC := C.tsubstFastAt_eq s dd td hd hn
        have hf := f.tsubstFastAt_eq s dd td hd hn
        have hg := g.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA hB hC hf hg ⊢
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
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC ht ⊢; rw [hC, ht]; rfl
    | .boolRec C t u0 u1 => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have h0 := u0.tsubstFastAt_eq s dd td hd hn
        have h1 := u1.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC ht h0 h1 ⊢
        rw [hC, ht, h0, h1]; rfl
    | .succ t => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ht ⊢; rw [ht]
    | .natRec C z sTerm t => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hz := z.tsubstFastAt_eq s dd td hd hn
        have hs := sTerm.tsubstFastAt_eq s dd (td + 2) hd (Feijoa.Syntax.eq_addk 2 hn)
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hz hs ht ⊢
        rw [hC, hz, hs, ht]; rfl
    | .inl t => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ht ⊢; rw [ht]
    | .inr t => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ht ⊢; rw [ht]
    | .sumRec C u v t => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hu := u.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hv := v.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hu hv ht ⊢
        rw [hC, hu, hv, ht]; rfl
    | .lam A t => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have ht := t.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hA ht ⊢; rw [hA, ht]; rfl
    | .app f u => by
        have hf := f.tsubstFastAt_eq s dd td hd hn
        have hu := u.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hf hu ⊢; rw [hf, hu]
    | .pair t u => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have hu := u.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ht hu ⊢; rw [ht, hu]
    | .fst t => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ht ⊢; rw [ht]
    | .snd t => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ht ⊢; rw [ht]
    | .plam t => by
        have ht := t.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ht ⊢
        rw [TSub.dshift_liftN, ht]; rfl
    | .papp p _ => by
        have hp := p.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hp ⊢; rw [hp]
    | .split _ t _ u => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have hu := u.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ht hu ⊢; rw [ht, hu]
    | .com A _ _ _ t b => by
        have hA := A.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have ht := t.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hA ht hb ⊢
        rw [TSub.dshift_liftN, hA, ht, hb]; rfl
    | .fhcom A _ _ _ t b => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have ht := t.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hA ht hb ⊢
        rw [TSub.dshift_liftN, hA, ht, hb]; rfl
    | .ann t A => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have hA := A.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ht hA ⊢; rw [ht, hA]
    | .cSum a b => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha hb ⊢; rw [ha, hb]
    | .cPi a b => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hb := b.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha hb ⊢; rw [ha, hb]; rfl
    | .cSigma a b => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hb := b.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha hb ⊢; rw [ha, hb]; rfl
    | .cPathP a a0 a1 => by
        have ha := a.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have h1 := a1.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha h0 h1 ⊢
        rw [TSub.dshift_liftN, ha, h0, h1]; rfl
    | .cGlue _ t e b => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have he := e.tsubstFastAt_eq s dd td hd hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ht he hb ⊢; rw [ht, he, hb]
    | .lift a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha ⊢; rw [ha]
    | .glueTm _ T e B t a => by
        have hT := T.tsubstFastAt_eq s dd td hd hn
        have he := e.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd td hd hn
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hT he hB ht ha ⊢
        rw [hT, he, hB, ht, ha]
    | .unglue _ e B g => by
        have he := e.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd td hd hn
        have hg := g.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at he hB hg ⊢; rw [he, hB, hg]
    | .cons h t => by
        have hh := h.tsubstFastAt_eq s dd td hd hn
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hh ht ⊢; rw [hh, ht]
    | .listRec C z c xs => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hz := z.tsubstFastAt_eq s dd td hd hn
        have hc := c.tsubstFastAt_eq s dd (td + 3) hd (Feijoa.Syntax.eq_addk 3 hn)
        have hxs := xs.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hz hc hxs ⊢
        rw [hC, hz, hc, hxs]; rfl
    | .cList a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha ⊢; rw [ha]
    | .s1Rec C b l x => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hb := b.tsubstFastAt_eq s dd td hd hn
        have hl := l.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hb hl hx ⊢
        rw [TSub.dshift_liftN, hC, hb, hl, hx]; rfl
    | .merid a _ => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha ⊢; rw [ha]
    | .suspRec C nTerm sTerm m x => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hnT := nTerm.tsubstFastAt_eq s dd td hd hn
        have hsT := sTerm.tsubstFastAt_eq s dd td hd hn
        have hm := m.tsubstFastAt_eq s (dd + 1) (td + 1) (Feijoa.Syntax.eq_addk 1 hd) (Feijoa.Syntax.eq_addk 1 hn)
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hnT hsT hm hx ⊢
        rw [TSub.dshift_liftN, hC, hnT, hsT, hm, hx]; rfl
    | .coeHit A _ _ b => by
        have hA := A.tsubstFastAt_eq s (dd + 1) td (Feijoa.Syntax.eq_addk 1 hd) hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hA hb ⊢
        rw [TSub.dshift_liftN, hA, hb]; rfl
    | .cSusp a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha ⊢; rw [ha]
    | .inTrunc a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha ⊢; rw [ha]
    | .squash x y _ => by
        have hx := x.tsubstFastAt_eq s dd td hd hn
        have hy := y.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hx hy ⊢; rw [hx, hy]
    | .truncRec C f sq x => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hf := f.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hsq := sq.tsubstFastAt_eq s dd td hd hn
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hf hsq hx ⊢
        rw [hC, hf, hsq, hx]; rfl
    | .cTrunc a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha ⊢; rw [ha]
    | .idIn _ p => by
        have hp := p.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hp ⊢; rw [hp]
    | .idRec A a0 C dTerm e => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have hC := C.tsubstFastAt_eq s dd (td + 2) hd (Feijoa.Syntax.eq_addk 2 hn)
        have hdT := dTerm.tsubstFastAt_eq s dd td hd hn
        have he := e.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hA h0 hC hdT he ⊢
        rw [hA, h0, hC, hdT, he]; rfl
    | .cId a a0 a1 => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have h1 := a1.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha h0 h1 ⊢; rw [ha, h0, h1]
    | .quotIn a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha ⊢; rw [ha]
    | .quotEq a0 a1 rel _ => by
        have h0 := a0.tsubstFastAt_eq s dd td hd hn
        have h1 := a1.tsubstFastAt_eq s dd td hd hn
        have hr := rel.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at h0 h1 hr ⊢; rw [h0, h1, hr]
    | .quotTrunc x y p q _ _ => by
        have hx := x.tsubstFastAt_eq s dd td hd hn
        have hy := y.tsubstFastAt_eq s dd td hd hn
        have hp := p.tsubstFastAt_eq s dd td hd hn
        have hq := q.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hx hy hp hq ⊢; rw [hx, hy, hp, hq]
    | .quotRec C f eq tr x => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hf := f.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have heq := eq.tsubstFastAt_eq s dd td hd hn
        have htr := tr.tsubstFastAt_eq s dd td hd hn
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hf heq htr hx ⊢
        rw [hC, hf, heq, htr, hx]; rfl
    | .cQuot a r => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hr := r.tsubstFastAt_eq s dd (td + 2) hd (Feijoa.Syntax.eq_addk 2 hn)
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha hr ⊢; rw [ha, hr]; rfl
    | .inlP a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha ⊢; rw [ha]
    | .inrP b => by
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hb ⊢; rw [hb]
    | .glueP f g c _ => by
        have hf := f.tsubstFastAt_eq s dd td hd hn
        have hg := g.tsubstFastAt_eq s dd td hd hn
        have hc := c.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hf hg hc ⊢; rw [hf, hg, hc]
    | .pushoutRec M fl fr fg x => by
        have hM := M.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hfl := fl.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hfr := fr.tsubstFastAt_eq s dd (td + 1) hd (Feijoa.Syntax.eq_addk 1 hn)
        have hfg := fg.tsubstFastAt_eq s (dd + 1) (td + 1) (Feijoa.Syntax.eq_addk 1 hd) (Feijoa.Syntax.eq_addk 1 hn)
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hM hfl hfr hfg hx ⊢
        rw [TSub.dshift_liftN, hM, hfl, hfr, hfg, hx]; rfl
    | .cPushout a b c f g => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        have hc := c.tsubstFastAt_eq s dd td hd hn
        have hf := f.tsubstFastAt_eq s dd td hd hn
        have hg := g.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha hb hc hf hg ⊢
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

private theorem Dim.dsubstFastAt_eq {k0 d0 : Nat} (s : FastDSub k0 d0) (dd : Nat) :
    (r : Dim (d0 + dd)) → r.dsubstFastAt s dd rfl = r.subst (DSub.liftN dd s.toDSub)
  | .zero => rfl
  | .one => rfl
  | .var i => s.applyDim_eq dd i

private theorem Cof.dsubstFastAt_eq {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    (φ : Cof d) →
      φ.dsubstFastAt s dd hd =
        match hd with
        | rfl => φ.dsubst (DSub.liftN dd s.toDSub)
  | .ceq r u => by subst hd; simp only [Cof.dsubstFastAt, Cof.dsubst, Dim.dsubstFastAt_eq]
  | .cor a b => by
      have ha := a.dsubstFastAt_eq s dd hd
      have hb := b.dsubstFastAt_eq s dd hd
      subst hd; dsimp only [Cof.dsubstFastAt, Cof.dsubst] at ha hb ⊢; rw [ha, hb]
  | .cand a b => by
      have ha := a.dsubstFastAt_eq s dd hd
      have hb := b.dsubstFastAt_eq s dd hd
      subst hd; dsimp only [Cof.dsubstFastAt, Cof.dsubst] at ha hb ⊢; rw [ha, hb]
  | .call a => by
      have ha := a.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
      subst hd; dsimp only [Cof.dsubstFastAt, Cof.dsubst] at ha ⊢; rw [ha]; rfl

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
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at hA hB ⊢; rw [hA, hB]
    | .pi A B => by
        have hA := A.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at hA hB ⊢; rw [hA, hB]
    | .sigma A B => by
        have hA := A.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at hA hB ⊢; rw [hA, hB]
    | .pathP A a0 a1 => by
        have hA := A.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have h0 := a0.dsubstFastAt_eq s dd hd
        have h1 := a1.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at hA h0 h1 ⊢; rw [hA, h0, h1]; rfl
    | .el a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at ha ⊢; rw [ha]
    | .glue φ T e B => by
        have hT := T.dsubstFastAt_eq s dd hd
        have he := e.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at hT he hB ⊢
        rw [φ.dsubstFastAt_eq s dd rfl, hT, he, hB]
    | .list A => by
        have hA := A.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at hA ⊢; rw [hA]
    | .susp A => by
        have hA := A.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at hA ⊢; rw [hA]
    | .trunc A => by
        have hA := A.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at hA ⊢; rw [hA]
    | .id A a0 a1 => by
        have hA := A.dsubstFastAt_eq s dd hd
        have h0 := a0.dsubstFastAt_eq s dd hd
        have h1 := a1.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at hA h0 h1 ⊢; rw [hA, h0, h1]
    | .quot A R => by
        have hA := A.dsubstFastAt_eq s dd hd
        have hR := R.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at hA hR ⊢; rw [hA, hR]
    | .pushout A B C f g => by
        have hA := A.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        have hC := C.dsubstFastAt_eq s dd hd
        have hf := f.dsubstFastAt_eq s dd hd
        have hg := g.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Ty.dsubstFastAt, Ty.dsubst] at hA hB hC hf hg ⊢; rw [hA, hB, hC, hf, hg]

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
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hC ht ⊢; rw [hC, ht]
    | .boolRec C t u0 u1 => by
        have hC := C.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        have h0 := u0.dsubstFastAt_eq s dd hd
        have h1 := u1.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hC ht h0 h1 ⊢; rw [hC, ht, h0, h1]
    | .succ t => by
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ht ⊢; rw [ht]
    | .natRec C z sTerm t => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hz := z.dsubstFastAt_eq s dd hd
        have hs := sTerm.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hC hz hs ht ⊢; rw [hC, hz, hs, ht]
    | .inl t => by
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ht ⊢; rw [ht]
    | .inr t => by
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ht ⊢; rw [ht]
    | .sumRec C u v t => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hu := u.dsubstFastAt_eq s dd hd
        have hv := v.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hC hu hv ht ⊢; rw [hC, hu, hv, ht]
    | .lam A t => by
        have hA := A.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hA ht ⊢; rw [hA, ht]
    | .app f u => by
        have hf := f.dsubstFastAt_eq s dd hd
        have hu := u.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hf hu ⊢; rw [hf, hu]
    | .pair t u => by
        have ht := t.dsubstFastAt_eq s dd hd
        have hu := u.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ht hu ⊢; rw [ht, hu]
    | .fst t => by
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ht ⊢; rw [ht]
    | .snd t => by
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ht ⊢; rw [ht]
    | .plam t => by
        have ht := t.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ht ⊢; rw [ht]; rfl
    | .papp p r => by
        have hp := p.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hp ⊢; rw [r.dsubstFastAt_eq s dd, hp]
    | .split φ t ψ u => by
        have ht := t.dsubstFastAt_eq s dd hd
        have hu := u.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ht hu ⊢
        rw [φ.dsubstFastAt_eq s dd rfl, ψ.dsubstFastAt_eq s dd rfl, ht, hu]
    | .com A r r' φ t b => by
        have hA := A.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have ht := t.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hA ht hb ⊢
        rw [r.dsubstFastAt_eq s dd, r'.dsubstFastAt_eq s dd, φ.dsubstFastAt_eq s dd rfl, hA, ht, hb]; rfl
    | .fhcom A r r' φ t b => by
        have hA := A.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hA ht hb ⊢
        rw [r.dsubstFastAt_eq s dd, r'.dsubstFastAt_eq s dd, φ.dsubstFastAt_eq s dd rfl, hA, ht, hb]; rfl
    | .ann t A => by
        have ht := t.dsubstFastAt_eq s dd hd
        have hA := A.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ht hA ⊢; rw [ht, hA]
    | .cSum a b => by
        have ha := a.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha hb ⊢; rw [ha, hb]
    | .cPi a b => by
        have ha := a.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha hb ⊢; rw [ha, hb]
    | .cSigma a b => by
        have ha := a.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha hb ⊢; rw [ha, hb]
    | .cPathP a a0 a1 => by
        have ha := a.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have h0 := a0.dsubstFastAt_eq s dd hd
        have h1 := a1.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha h0 h1 ⊢; rw [ha, h0, h1]; rfl
    | .cGlue φ t e b => by
        have ht := t.dsubstFastAt_eq s dd hd
        have he := e.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ht he hb ⊢
        rw [φ.dsubstFastAt_eq s dd rfl, ht, he, hb]
    | .lift a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha ⊢; rw [ha]
    | .glueTm φ T e B t a => by
        have hT := T.dsubstFastAt_eq s dd hd
        have he := e.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hT he hB ht ha ⊢
        rw [φ.dsubstFastAt_eq s dd rfl, hT, he, hB, ht, ha]
    | .unglue φ e B g => by
        have he := e.dsubstFastAt_eq s dd hd
        have hB := B.dsubstFastAt_eq s dd hd
        have hg := g.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at he hB hg ⊢
        rw [φ.dsubstFastAt_eq s dd rfl, he, hB, hg]
    | .cons h t => by
        have hh := h.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hh ht ⊢; rw [hh, ht]
    | .listRec C z c xs => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hz := z.dsubstFastAt_eq s dd hd
        have hc := c.dsubstFastAt_eq s dd hd
        have hxs := xs.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hC hz hc hxs ⊢; rw [hC, hz, hc, hxs]
    | .cList a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha ⊢; rw [ha]
    | .loop r => by
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst]; rw [r.dsubstFastAt_eq s dd]
    | .s1Rec C b l x => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        have hl := l.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hC hb hl hx ⊢; rw [hC, hb, hl, hx]; rfl
    | .merid a r => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha ⊢; rw [r.dsubstFastAt_eq s dd, ha]
    | .suspRec C nTerm sTerm m x => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hnT := nTerm.dsubstFastAt_eq s dd hd
        have hsT := sTerm.dsubstFastAt_eq s dd hd
        have hm := m.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hC hnT hsT hm hx ⊢; rw [hC, hnT, hsT, hm, hx]; rfl
    | .coeHit A r r' b => by
        have hA := A.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hA hb ⊢
        rw [r.dsubstFastAt_eq s dd, r'.dsubstFastAt_eq s dd, hA, hb]; rfl
    | .cSusp a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha ⊢; rw [ha]
    | .inTrunc a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha ⊢; rw [ha]
    | .squash x y r => by
        have hx := x.dsubstFastAt_eq s dd hd
        have hy := y.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hx hy ⊢; rw [r.dsubstFastAt_eq s dd, hx, hy]
    | .truncRec C f sq x => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hf := f.dsubstFastAt_eq s dd hd
        have hsq := sq.dsubstFastAt_eq s dd hd
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hC hf hsq hx ⊢; rw [hC, hf, hsq, hx]
    | .cTrunc a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha ⊢; rw [ha]
    | .idIn φ p => by
        have hp := p.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hp ⊢; rw [φ.dsubstFastAt_eq s dd rfl, hp]
    | .idRec A a0 C dTerm e => by
        have hA := A.dsubstFastAt_eq s dd hd
        have h0 := a0.dsubstFastAt_eq s dd hd
        have hC := C.dsubstFastAt_eq s dd hd
        have hdT := dTerm.dsubstFastAt_eq s dd hd
        have he := e.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hA h0 hC hdT he ⊢; rw [hA, h0, hC, hdT, he]
    | .cId a a0 a1 => by
        have ha := a.dsubstFastAt_eq s dd hd
        have h0 := a0.dsubstFastAt_eq s dd hd
        have h1 := a1.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha h0 h1 ⊢; rw [ha, h0, h1]
    | .quotIn a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha ⊢; rw [ha]
    | .quotEq a0 a1 rel r => by
        have h0 := a0.dsubstFastAt_eq s dd hd
        have h1 := a1.dsubstFastAt_eq s dd hd
        have hr := rel.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at h0 h1 hr ⊢; rw [r.dsubstFastAt_eq s dd, h0, h1, hr]
    | .quotTrunc x y p q r s' => by
        have hx := x.dsubstFastAt_eq s dd hd
        have hy := y.dsubstFastAt_eq s dd hd
        have hp := p.dsubstFastAt_eq s dd hd
        have hq := q.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hx hy hp hq ⊢
        rw [r.dsubstFastAt_eq s dd, s'.dsubstFastAt_eq s dd, hx, hy, hp, hq]
    | .quotRec C f eq tr x => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hf := f.dsubstFastAt_eq s dd hd
        have heq := eq.dsubstFastAt_eq s dd hd
        have htr := tr.dsubstFastAt_eq s dd hd
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hC hf heq htr hx ⊢; rw [hC, hf, heq, htr, hx]
    | .cQuot a r => by
        have ha := a.dsubstFastAt_eq s dd hd
        have hr := r.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha hr ⊢; rw [ha, hr]
    | .inlP a => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha ⊢; rw [ha]
    | .inrP b => by
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hb ⊢; rw [hb]
    | .glueP f g c r => by
        have hf := f.dsubstFastAt_eq s dd hd
        have hg := g.dsubstFastAt_eq s dd hd
        have hc := c.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hf hg hc ⊢; rw [r.dsubstFastAt_eq s dd, hf, hg, hc]
    | .pushoutRec M fl fr fg x => by
        have hM := M.dsubstFastAt_eq s dd hd
        have hfl := fl.dsubstFastAt_eq s dd hd
        have hfr := fr.dsubstFastAt_eq s dd hd
        have hfg := fg.dsubstFastAt_eq s (dd + 1) (Feijoa.Syntax.eq_addk 1 hd)
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hM hfl hfr hfg hx ⊢
        rw [hM, hfl, hfr, hfg, hx]; rfl
    | .cPushout a b c f g => by
        have ha := a.dsubstFastAt_eq s dd hd
        have hb := b.dsubstFastAt_eq s dd hd
        have hc := c.dsubstFastAt_eq s dd hd
        have hf := f.dsubstFastAt_eq s dd hd
        have hg := g.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha hb hc hf hg ⊢; rw [ha, hb, hc, hf, hg]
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
