import Feijoa.Syntax.SubstLaws
import Feijoa.Syntax.Tick

/-!
# Verified Zero-Closure Substitutions & Context Lookup (`Feijoa.Syntax.FastSubst`)

Zero-closure, integer-indexed, single-pass implementations of the kernel's hot
substitution, shifting, weakening, and context-lookup operations (`M10.0d`, defect
`D17`, issue #2; `docs/design/fast-subst.md`):

- `Ty.shiftDT` / `Tm.shiftDT`: combined dimension + term shift with integer cutoffs
  and deltas (zero closures, zero `Fin.cases`, zero dependent casts), specializing to
  `tshiftFast`, `dshiftFast`, `closedShiftFast`, `listMotiveFast`, `Ctx.lookupFast`,
  and `Ctx.dshiftFast`.
- `FastTSub` + `Ty.tsubstFast` / `Tm.tsubstFast`: defunctionalized parallel term
  substitution with integer `(dd, td)` binder depths, shifting substituted terms at
  most once per actual occurrence (and $O(1)$ at depth `(0, 0)`).
- `FastDSub` + `Ty.dsubstFast` / `Tm.dsubstFast` / `Ctx.dsubstFast`: zero-closure
  dimension substitution with integer `dd` binder depth for both `dsubst1` and
  general `cofSolve` unifiers `θ : DSub`.

Every fast operation is proved propositionally equal (`=`) to its declarative
counterpart in `Feijoa.Syntax.Subst` strictly within `[propext, Quot.sound]`,
leaving `SubstLaws`, `Rules`, `Model`, `Extract`, and all existing pinned
theorems in `Feijoa.Audit` untouched.
-/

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

/-! ## 2. Combined Zero-Closure Single-Pass Shift (`shiftDT`) -/

def Dim.dshiftAt {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') : Dim d → Dim d'
  | .zero => .zero
  | .one => .one
  | .var i =>
      if h : i.val < dcut then .var ⟨i.val, by omega⟩
      else .var ⟨i.val + ddelta, by omega⟩

theorem Dim.dshiftAt_eq {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') :
    (r : Dim d) → r.dshiftAt dcut ddelta hd = r.subst (DSub.shiftAt dcut ddelta hd)
  | .zero => rfl
  | .one => rfl
  | .var _ => rfl

/-- The single source of `Cof.dshiftAt` (issue #124): one `MonadTick.tick` per `Cof` node; see
    `Ty.shiftDTM`. -/
@[specialize] def Cof.dshiftAtM {m : Type → Type} [Monad m] [MonadTick m] {d d' : Nat}
    (dcut ddelta : Nat) (hd : d + ddelta ≤ d') : Cof d → m (Cof d')
  | .ceq r s => do MonadTick.tick; pure (.ceq (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd))
  | .cor a b => do
      MonadTick.tick
      let w0 ← a.dshiftAtM dcut ddelta hd
      let w1 ← b.dshiftAtM dcut ddelta hd
      pure (.cor w0 w1)
  | .cand a b => do
      MonadTick.tick
      let w0 ← a.dshiftAtM dcut ddelta hd
      let w1 ← b.dshiftAtM dcut ddelta hd
      pure (.cand w0 w1)
  | .call a => do
      MonadTick.tick
      let w0 ← a.dshiftAtM (dcut + 1) ddelta (by omega)
      pure (.call w0)

/-- Shift a cofibration's dimension variables at or above `dcut` by `ddelta`: `Cof.dshiftAtM` run
    in `Id`. -/
def Cof.dshiftAt {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (φ : Cof d) : Cof d' :=
  Id.run (φ.dshiftAtM dcut ddelta hd)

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

mutual
  /-- The single source of `Ty.shiftDT` (issue #124): one `MonadTick.tick` per `Ty` or `Tm`
      node, plus `Cof.dshiftAtM`'s ticks for each cofibration. `Ty.shiftDT` runs it in `Id`,
      where `tick` does nothing and specialization removes the monad; `Feijoa/Cost/Steps.lean`
      runs it in `Cost` and counts the ticks. -/
  @[specialize] def Ty.shiftDTM {m : Type → Type} [Monad m] [MonadTick m] {d d' n n' : Nat}
      (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') : Ty d n → m (Ty d' n')
    | .empty => do MonadTick.tick; pure .empty
    | .unit => do MonadTick.tick; pure .unit
    | .bool => do MonadTick.tick; pure .bool
    | .nat => do MonadTick.tick; pure .nat
    | .sum A B => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← B.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.sum w0 w1)
    | .pi A B => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← B.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        pure (.pi w0 w1)
    | .sigma A B => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← B.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        pure (.sigma w0 w1)
    | .pathP A a0 a1 => do
        MonadTick.tick
        let w0 ← A.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w1 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← a1.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.pathP w0 w1 w2)
    | .u l => do MonadTick.tick; pure (.u l)
    | .el a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.el w0)
    | .glue φ T e B => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← T.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← e.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← B.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.glue c0 w0 w1 w2)
    | .list A => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.list w0)
    | .s1 => do MonadTick.tick; pure .s1
    | .susp A => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.susp w0)
    | .trunc A => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.trunc w0)
    | .id A a0 a1 => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← a1.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.id w0 w1 w2)
    | .quot A R => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← R.shiftDTM dcut ddelta hd (tcut + 2) tdelta (by omega)
        pure (.quot w0 w1)
    | .pushout A B C f g => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← B.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← C.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← f.shiftDTM dcut ddelta hd tcut tdelta hn
        let w4 ← g.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.pushout w0 w1 w2 w3 w4)

  /-- The single source of `Tm.shiftDT` (issue #124); see `Ty.shiftDTM`. -/
  @[specialize] def Tm.shiftDTM {m : Type → Type} [Monad m] [MonadTick m] {d d' n n' : Nat}
      (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') : Tm d n → m (Tm d' n')
    | .var x => do
        MonadTick.tick
        pure (
          if h : x.val < tcut then .var ⟨x.val, by omega⟩ else .var ⟨x.val + tdelta, by omega⟩)
    | .const c ls => do MonadTick.tick; pure (.const c ls)
    | .emptyRec C t => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.emptyRec w0 w1)
    | .tt => do MonadTick.tick; pure .tt
    | .true => do MonadTick.tick; pure .true
    | .false => do MonadTick.tick; pure .false
    | .boolRec C t u0 u1 => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← u0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← u1.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.boolRec w0 w1 w2 w3)
    | .zero => do MonadTick.tick; pure .zero
    | .natLit k => do MonadTick.tick; pure (.natLit k)
    | .succ t => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.succ w0)
    | .natRec C z s t => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← z.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← s.shiftDTM dcut ddelta hd (tcut + 2) tdelta (by omega)
        let w3 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.natRec w0 w1 w2 w3)
    | .inl t => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.inl w0)
    | .inr t => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.inr w0)
    | .sumRec C u v t => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← u.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w2 ← v.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w3 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.sumRec w0 w1 w2 w3)
    | .lam A t => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← t.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        pure (.lam w0 w1)
    | .app f u => do
        MonadTick.tick
        let w0 ← f.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← u.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.app w0 w1)
    | .pair t u => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← u.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.pair w0 w1)
    | .fst t => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.fst w0)
    | .snd t => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.snd w0)
    | .plam t => do
        MonadTick.tick
        let w0 ← t.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        pure (.plam w0)
    | .papp p r => do
        MonadTick.tick
        let w0 ← p.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.papp w0 (r.dshiftAt dcut ddelta hd))
    | .abort => do MonadTick.tick; pure .abort
    | .split φ t ψ u => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let c1 ← ψ.dshiftAtM dcut ddelta hd
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← u.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.split c0 w0 c1 w1)
    | .com A r r' φ t b => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← A.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w1 ← t.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w2 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.com w0 (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) c0 w1 w2)
    | .fhcom A r r' φ t b => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← t.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w2 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.fhcom w0 (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) c0 w1 w2)
    | .ann t A => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.ann w0 w1)
    | .cEmpty l => do MonadTick.tick; pure (.cEmpty l)
    | .cUnit l => do MonadTick.tick; pure (.cUnit l)
    | .cBool l => do MonadTick.tick; pure (.cBool l)
    | .cNat l => do MonadTick.tick; pure (.cNat l)
    | .cU l j => do MonadTick.tick; pure (.cU l j)
    | .cSum a b => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cSum w0 w1)
    | .cPi a b => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← b.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        pure (.cPi w0 w1)
    | .cSigma a b => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← b.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        pure (.cSigma w0 w1)
    | .cPathP a a0 a1 => do
        MonadTick.tick
        let w0 ← a.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w1 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← a1.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cPathP w0 w1 w2)
    | .cGlue φ t e b => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← e.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cGlue c0 w0 w1 w2)
    | .lift a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.lift w0)
    | .glueTm φ T e B t a => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← T.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← e.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← B.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w4 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.glueTm c0 w0 w1 w2 w3 w4)
    | .unglue φ e B g => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← e.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← B.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← g.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.unglue c0 w0 w1 w2)
    | .nil => do MonadTick.tick; pure .nil
    | .cons h t => do
        MonadTick.tick
        let w0 ← h.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cons w0 w1)
    | .listRec C z c xs => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← z.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← c.shiftDTM dcut ddelta hd (tcut + 3) tdelta (by omega)
        let w3 ← xs.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.listRec w0 w1 w2 w3)
    | .cList a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cList w0)
    | .base => do MonadTick.tick; pure .base
    | .loop r => do MonadTick.tick; pure (.loop (r.dshiftAt dcut ddelta hd))
    | .s1Rec C b l x => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← l.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w3 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.s1Rec w0 w1 w2 w3)
    | .cS1 l => do MonadTick.tick; pure (.cS1 l)
    | .north => do MonadTick.tick; pure .north
    | .south => do MonadTick.tick; pure .south
    | .merid a r => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.merid w0 (r.dshiftAt dcut ddelta hd))
    | .suspRec C nTerm sTerm m x => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← nTerm.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← sTerm.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← m.shiftDTM (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega)
        let w4 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.suspRec w0 w1 w2 w3 w4)
    | .coeHit A r r' b => do
        MonadTick.tick
        let w0 ← A.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w1 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.coeHit w0 (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) w1)
    | .cSusp a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cSusp w0)
    | .inTrunc a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.inTrunc w0)
    | .squash x y r => do
        MonadTick.tick
        let w0 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← y.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.squash w0 w1 (r.dshiftAt dcut ddelta hd))
    | .truncRec C f sq x => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← f.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w2 ← sq.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.truncRec w0 w1 w2 w3)
    | .cTrunc a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cTrunc w0)
    | .idIn φ p => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← p.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.idIn c0 w0)
    | .idRec A a0 C dTerm e => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← C.shiftDTM dcut ddelta hd (tcut + 2) tdelta (by omega)
        let w3 ← dTerm.shiftDTM dcut ddelta hd tcut tdelta hn
        let w4 ← e.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.idRec w0 w1 w2 w3 w4)
    | .cId a a0 a1 => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← a1.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cId w0 w1 w2)
    | .quotIn a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.quotIn w0)
    | .quotEq a0 a1 rel r => do
        MonadTick.tick
        let w0 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← a1.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← rel.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.quotEq w0 w1 w2 (r.dshiftAt dcut ddelta hd))
    | .quotTrunc x y p q r s => do
        MonadTick.tick
        let w0 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← y.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← p.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← q.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.quotTrunc w0 w1 w2 w3 (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd))
    | .quotRec C f eq tr x => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← f.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w2 ← eq.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← tr.shiftDTM dcut ddelta hd tcut tdelta hn
        let w4 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.quotRec w0 w1 w2 w3 w4)
    | .cQuot a r => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← r.shiftDTM dcut ddelta hd (tcut + 2) tdelta (by omega)
        pure (.cQuot w0 w1)
    | .inlP a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.inlP w0)
    | .inrP b => do
        MonadTick.tick
        let w0 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.inrP w0)
    | .glueP f g c r => do
        MonadTick.tick
        let w0 ← f.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← g.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← c.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.glueP w0 w1 w2 (r.dshiftAt dcut ddelta hd))
    | .pushoutRec M fl fr fg x => do
        MonadTick.tick
        let w0 ← M.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← fl.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w2 ← fr.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w3 ← fg.shiftDTM (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega)
        let w4 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.pushoutRec w0 w1 w2 w3 w4)
    | .cPushout a b c f g => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← c.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← f.shiftDTM dcut ddelta hd tcut tdelta hn
        let w4 ← g.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cPushout w0 w1 w2 w3 w4)
end

/-- Shift a type's dimension variables at or above `dcut` by `ddelta` and its term variables at or
    above `tcut` by `tdelta`, in one pass: `Ty.shiftDTM` run in `Id`. -/
def Ty.shiftDT {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') (A : Ty d n) : Ty d' n' :=
  Id.run (A.shiftDTM dcut ddelta hd tcut tdelta hn)

/-- `Ty.shiftDT` for terms: `Tm.shiftDTM` run in `Id`. -/
def Tm.shiftDT {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') (t : Tm d n) : Tm d' n' :=
  Id.run (t.shiftDTM dcut ddelta hd tcut tdelta hn)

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

/-! ### Specializations of `shiftDT` (`tshiftFast`, `dshiftFast`, `closedShiftFast`, `listMotiveFast`, `Ctx.lookupFast`) -/

def Ty.tshiftFast {d n : Nat} (A : Ty d n) : Ty d (n + 1) :=
  A.shiftDT 0 0 (Nat.le_refl _) 0 1 (Nat.le_refl _)

def Tm.tshiftFast {d n : Nat} (t : Tm d n) : Tm d (n + 1) :=
  t.shiftDT 0 0 (Nat.le_refl _) 0 1 (Nat.le_refl _)

def Ty.dshiftFast {d n : Nat} (A : Ty d n) : Ty (d + 1) n :=
  A.shiftDT 0 1 (Nat.le_refl _) 0 0 (Nat.le_refl _)

def Tm.dshiftFast {d n : Nat} (t : Tm d n) : Tm (d + 1) n :=
  t.shiftDT 0 1 (Nat.le_refl _) 0 0 (Nat.le_refl _)

def Ty.closedShiftFast {d n : Nat} (A : Ty 0 0) : Ty d n :=
  match d, n with
  | 0, 0 => A
  | d, n => A.shiftDT 0 0 (Nat.zero_le d) 0 0 (Nat.zero_le n)

def Tm.closedShiftFast {d n : Nat} (t : Tm 0 0) : Tm d n :=
  match d, n with
  | 0, 0 => t
  | d, n => t.shiftDT 0 0 (Nat.zero_le d) 0 0 (Nat.zero_le n)

def Ty.listMotiveFast {d n : Nat} (A : Ty d (n + 1)) : Ty d (n + 2) :=
  A.shiftDT 0 0 (Nat.le_refl _) 1 1 (Nat.le_refl _)

def Ctx.lookupFastAux {d n : Nat} :
    ∀ {m : Nat} (shift : Nat), m + shift = n → Ctx d m → (k : Nat) → k < m → Ty d n
  | _ + 1, shift, hm, .snoc _ A, 0, _ =>
      A.shiftDT 0 0 (Nat.le_refl _) 0 (shift + 1) (by omega)
  | _ + 1, shift, hm, .snoc Γ _, k + 1, hk =>
      Γ.lookupFastAux (shift + 1) (by omega) k (Nat.lt_of_succ_lt_succ hk)

def Ctx.lookupFast {d n : Nat} (Γ : Ctx d n) (x : Fin n) : Ty d n :=
  Γ.lookupFastAux 0 (Nat.add_zero n) x.val x.isLt

def Ctx.dshiftFast {d : Nat} : ∀ {n : Nat}, Ctx d n → Ctx (d + 1) n
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => .snoc Γ.dshiftFast A.dshiftFast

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

/-- Defunctionalized representation of every parallel term substitution used by the kernel. -/
inductive FastTSub : Nat → Nat → Nat → Type where
  | single {d n : Nat} (u : Tm d n) : FastTSub d n (n + 1)
  | pair2 {d n : Nat} (u1 u0 : Tm d n) : FastTSub d n (n + 2)
  | pair3 {d n : Nat} (u2 u1 u0 : Tm d n) : FastTSub d n (n + 3)
  | replace0 {d n : Nat} (u : Tm d (n + 1)) : FastTSub d (n + 1) (n + 1)
  | natStep {d n : Nat} : FastTSub d (n + 2) (n + 1)
  | listStep {d n : Nat} : FastTSub d (n + 3) (n + 1)
  | inlSub {d n : Nat} : FastTSub d (n + 1) (n + 1)
  | inrSub {d n : Nat} : FastTSub d (n + 1) (n + 1)
  | suspMerid {d n : Nat} : FastTSub (d + 1) (n + 1) (n + 1)
  | inTruncSub {d n : Nat} : FastTSub d (n + 1) (n + 1)
  | quotInSub {d n : Nat} : FastTSub d (n + 1) (n + 1)
  | spine {d m k : Nat} (args : Array (Tm d m)) (hlen : args.size = k) : FastTSub d m (m + k)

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
  | .spine args hlen => TSub.spine args hlen

/-- Shift a term by `(dd, td)` in one pass, with an $O(1)$ identity short-circuit at `(0, 0)`. -/
def shiftTerm {d0 m0 d : Nat} (dd td : Nat) (hd : d0 + dd = d) (u : Tm d0 m0) : Tm d (m0 + td) :=
  match dd with
  | 0 =>
      match td with
      | 0 => hd ▸ u
      | td + 1 => u.shiftDT 0 0 (by omega) 0 (td + 1) (Nat.le_refl _)
  | dd + 1 => u.shiftDT 0 (dd + 1) (by omega) 0 td (Nat.le_refl _)

theorem shiftTerm_eq {d0 m0 : Nat} (dd td : Nat) (u : Tm d0 m0) :
    shiftTerm dd td rfl u =
      (u.dsubst (DSub.shiftAt 0 dd (Nat.le_refl _))).tren (TRen.shiftAt 0 td (Nat.le_refl _)) := by
  cases dd with
  | zero =>
      cases td with
      | zero =>
          simp only [shiftTerm, DSub.shiftAt_zero_zero, TRen.shiftAt_zero_zero,
            Tm.dsubst_id, Tm.tren_id]
      | succ td => simp only [shiftTerm, Tm.shiftDT_eq]
  | succ dd => simp only [shiftTerm, Tm.shiftDT_eq]

/-- Apply a `FastTSub` to a variable under `dd` dimension binders and `td` term binders
    with zero closures and zero `Fin.cases`. -/
def FastTSub.applyVar {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : n0 + td = n) (x : Fin n) : Tm d (m0 + td) :=
  if hlt : x.val < td then
    .var ⟨x.val, by omega⟩
  else
    match s with
    | .single u =>
        if h0 : x.val = td then shiftTerm dd td hd u
        else .var ⟨x.val - 1, by omega⟩
    | .pair2 u1 u0 =>
        if h0 : x.val = td then shiftTerm dd td hd u0
        else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
        else .var ⟨x.val - 2, by omega⟩
    | .pair3 u2 u1 u0 =>
        if h0 : x.val = td then shiftTerm dd td hd u0
        else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
        else if h2 : x.val = td + 2 then shiftTerm dd td hd u2
        else .var ⟨x.val - 3, by omega⟩
    | .replace0 u =>
        if h0 : x.val = td then shiftTerm dd td hd u
        else .var ⟨x.val, by omega⟩
    | .natStep =>
        if h0 : x.val = td then .succ (.var ⟨td + 1, by omega⟩)
        else .var ⟨x.val + 1, by omega⟩
    | .listStep =>
        if h0 : x.val = td then .cons (.var ⟨td + 2, by omega⟩) (.var ⟨td + 1, by omega⟩)
        else .var ⟨x.val + 2, by omega⟩
    | .inlSub =>
        if h0 : x.val = td then .inl (.var ⟨td, by omega⟩)
        else .var ⟨x.val, by omega⟩
    | .inrSub =>
        if h0 : x.val = td then .inr (.var ⟨td, by omega⟩)
        else .var ⟨x.val, by omega⟩
    | .suspMerid =>
        if h0 : x.val = td then .merid (.var ⟨td, by omega⟩) (.var ⟨dd, by omega⟩)
        else .var ⟨x.val, by omega⟩
    | .inTruncSub =>
        if h0 : x.val = td then .inTrunc (.var ⟨td, by omega⟩)
        else .var ⟨x.val, by omega⟩
    | .quotInSub =>
        if h0 : x.val = td then .quotIn (.var ⟨td, by omega⟩)
        else .var ⟨x.val, by omega⟩
    | .spine args hlen =>
        let k := args.size
        if hsp : x.val < td + k then
          shiftTerm dd td hd (args[td + k - 1 - x.val]'(by omega))
        else .var ⟨x.val - k, by omega⟩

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

private theorem eq_addk {a b : Nat} (k : Nat) (h : a = b) : a + k = b + k := congrArg (· + k) h

mutual
  def Ty.tsubstFastAt {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
      (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      Ty d n → Ty d (m0 + td)
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B => .sum (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn)
    | .pi A B => .pi (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
    | .sigma A B => .sigma (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
    | .pathP A a0 a1 =>
        .pathP (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn)
          (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn)
    | .u l => .u l
    | .el a => .el (a.tsubstFastAt s dd td hd hn)
    | .glue φ T e B =>
        .glue φ (T.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn)
    | .list A => .list (A.tsubstFastAt s dd td hd hn)
    | .s1 => .s1
    | .susp A => .susp (A.tsubstFastAt s dd td hd hn)
    | .trunc A => .trunc (A.tsubstFastAt s dd td hd hn)
    | .id A a0 a1 =>
        .id (A.tsubstFastAt s dd td hd hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn)
    | .quot A R =>
        .quot (A.tsubstFastAt s dd td hd hn) (R.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn))
    | .pushout A B C f g =>
        .pushout (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn)
          (C.tsubstFastAt s dd td hd hn) (f.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn)

  def Tm.tsubstFastAt {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
      (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      Tm d n → Tm d (m0 + td)
    | .var x => s.applyVar dd td hd hn x
    | .const c ls => .const c ls
    | .emptyRec C t => .emptyRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 =>
        .boolRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn)
          (u0.tsubstFastAt s dd td hd hn) (u1.tsubstFastAt s dd td hd hn)
    | .zero => .zero
    | .natLit k => .natLit k
    | .succ t => .succ (t.tsubstFastAt s dd td hd hn)
    | .natRec C z sTerm t =>
        .natRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (z.tsubstFastAt s dd td hd hn)
          (sTerm.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) (t.tsubstFastAt s dd td hd hn)
    | .inl t => .inl (t.tsubstFastAt s dd td hd hn)
    | .inr t => .inr (t.tsubstFastAt s dd td hd hn)
    | .sumRec C u v t =>
        .sumRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (u.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (v.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn)
    | .lam A t => .lam (A.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
    | .app f u => .app (f.tsubstFastAt s dd td hd hn) (u.tsubstFastAt s dd td hd hn)
    | .pair t u => .pair (t.tsubstFastAt s dd td hd hn) (u.tsubstFastAt s dd td hd hn)
    | .fst t => .fst (t.tsubstFastAt s dd td hd hn)
    | .snd t => .snd (t.tsubstFastAt s dd td hd hn)
    | .plam t => .plam (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn)
    | .papp p r => .papp (p.tsubstFastAt s dd td hd hn) r
    | .abort => .abort
    | .split φ t ψ u => .split φ (t.tsubstFastAt s dd td hd hn) ψ (u.tsubstFastAt s dd td hd hn)
    | .com A r r' φ t b =>
        .com (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) r r' φ
          (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (b.tsubstFastAt s dd td hd hn)
    | .fhcom A r r' φ t b =>
        .fhcom (A.tsubstFastAt s dd td hd hn) r r' φ
          (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (b.tsubstFastAt s dd td hd hn)
    | .ann t A => .ann (t.tsubstFastAt s dd td hd hn) (A.tsubstFastAt s dd td hd hn)
    | .cEmpty l => .cEmpty l
    | .cUnit l => .cUnit l
    | .cBool l => .cBool l
    | .cNat l => .cNat l
    | .cU l j => .cU l j
    | .cSum a b => .cSum (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd td hd hn)
    | .cPi a b => .cPi (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
    | .cSigma a b => .cSigma (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
    | .cPathP a a0 a1 =>
        .cPathP (a.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn)
          (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn)
    | .cGlue φ t e b =>
        .cGlue φ (t.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd td hd hn)
    | .lift a => .lift (a.tsubstFastAt s dd td hd hn)
    | .glueTm φ T e B t a =>
        .glueTm φ (T.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn)
          (B.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd td hd hn) (a.tsubstFastAt s dd td hd hn)
    | .unglue φ e B g =>
        .unglue φ (e.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn)
    | .nil => .nil
    | .cons h t => .cons (h.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd td hd hn)
    | .listRec C z c xs =>
        .listRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (z.tsubstFastAt s dd td hd hn)
          (c.tsubstFastAt s dd (td + 3) hd (eq_addk 3 hn)) (xs.tsubstFastAt s dd td hd hn)
    | .cList a => .cList (a.tsubstFastAt s dd td hd hn)
    | .base => .base
    | .loop r => .loop r
    | .s1Rec C b l x =>
        .s1Rec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (b.tsubstFastAt s dd td hd hn)
          (l.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (x.tsubstFastAt s dd td hd hn)
    | .cS1 l => .cS1 l
    | .north => .north
    | .south => .south
    | .merid a r => .merid (a.tsubstFastAt s dd td hd hn) r
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (nTerm.tsubstFastAt s dd td hd hn)
          (sTerm.tsubstFastAt s dd td hd hn) (m.tsubstFastAt s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn))
          (x.tsubstFastAt s dd td hd hn)
    | .coeHit A r r' b =>
        .coeHit (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) r r' (b.tsubstFastAt s dd td hd hn)
    | .cSusp a => .cSusp (a.tsubstFastAt s dd td hd hn)
    | .inTrunc a => .inTrunc (a.tsubstFastAt s dd td hd hn)
    | .squash x y r => .squash (x.tsubstFastAt s dd td hd hn) (y.tsubstFastAt s dd td hd hn) r
    | .truncRec C f sq x =>
        .truncRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (f.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (sq.tsubstFastAt s dd td hd hn) (x.tsubstFastAt s dd td hd hn)
    | .cTrunc a => .cTrunc (a.tsubstFastAt s dd td hd hn)
    | .idIn φ p => .idIn φ (p.tsubstFastAt s dd td hd hn)
    | .idRec A a0 C dTerm e =>
        .idRec (A.tsubstFastAt s dd td hd hn) (a0.tsubstFastAt s dd td hd hn)
          (C.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) (dTerm.tsubstFastAt s dd td hd hn)
          (e.tsubstFastAt s dd td hd hn)
    | .cId a a0 a1 => .cId (a.tsubstFastAt s dd td hd hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn)
    | .quotIn a => .quotIn (a.tsubstFastAt s dd td hd hn)
    | .quotEq a0 a1 rel r =>
        .quotEq (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn) (rel.tsubstFastAt s dd td hd hn) r
    | .quotTrunc x y p q r s' =>
        .quotTrunc (x.tsubstFastAt s dd td hd hn) (y.tsubstFastAt s dd td hd hn)
          (p.tsubstFastAt s dd td hd hn) (q.tsubstFastAt s dd td hd hn) r s'
    | .quotRec C f eq tr x =>
        .quotRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (f.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (eq.tsubstFastAt s dd td hd hn) (tr.tsubstFastAt s dd td hd hn) (x.tsubstFastAt s dd td hd hn)
    | .cQuot a r =>
        .cQuot (a.tsubstFastAt s dd td hd hn) (r.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn))
    | .inlP a => .inlP (a.tsubstFastAt s dd td hd hn)
    | .inrP b => .inrP (b.tsubstFastAt s dd td hd hn)
    | .glueP f g c r =>
        .glueP (f.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn) (c.tsubstFastAt s dd td hd hn) r
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (M.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (fl.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (fr.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (fg.tsubstFastAt s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn))
          (x.tsubstFastAt s dd td hd hn)
    | .cPushout a b c f g =>
        .cPushout (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd td hd hn)
          (c.tsubstFastAt s dd td hd hn) (f.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn)
end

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
        have hB := B.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA hB ⊢; rw [hA, hB]; rfl
    | .sigma A B => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have hB := B.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Ty.tsubstFastAt, Ty.tsubst] at hA hB ⊢; rw [hA, hB]; rfl
    | .pathP A a0 a1 => by
        have hA := A.tsubstFastAt_eq s (dd + 1) td (eq_addk 1 hd) hn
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
        have hR := R.tsubstFastAt_eq s dd (td + 2) hd (eq_addk 2 hn)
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
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC ht ⊢; rw [hC, ht]; rfl
    | .boolRec C t u0 u1 => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have ht := t.tsubstFastAt_eq s dd td hd hn
        have h0 := u0.tsubstFastAt_eq s dd td hd hn
        have h1 := u1.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC ht h0 h1 ⊢
        rw [hC, ht, h0, h1]; rfl
    | .succ t => by
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ht ⊢; rw [ht]
    | .natRec C z sTerm t => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have hz := z.tsubstFastAt_eq s dd td hd hn
        have hs := sTerm.tsubstFastAt_eq s dd (td + 2) hd (eq_addk 2 hn)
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
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have hu := u.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have hv := v.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have ht := t.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hu hv ht ⊢
        rw [hC, hu, hv, ht]; rfl
    | .lam A t => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have ht := t.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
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
        have ht := t.tsubstFastAt_eq s (dd + 1) td (eq_addk 1 hd) hn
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
        have hA := A.tsubstFastAt_eq s (dd + 1) td (eq_addk 1 hd) hn
        have ht := t.tsubstFastAt_eq s (dd + 1) td (eq_addk 1 hd) hn
        have hb := b.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hA ht hb ⊢
        rw [TSub.dshift_liftN, hA, ht, hb]; rfl
    | .fhcom A _ _ _ t b => by
        have hA := A.tsubstFastAt_eq s dd td hd hn
        have ht := t.tsubstFastAt_eq s (dd + 1) td (eq_addk 1 hd) hn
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
        have hb := b.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha hb ⊢; rw [ha, hb]; rfl
    | .cSigma a b => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hb := b.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha hb ⊢; rw [ha, hb]; rfl
    | .cPathP a a0 a1 => by
        have ha := a.tsubstFastAt_eq s (dd + 1) td (eq_addk 1 hd) hn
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
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have hz := z.tsubstFastAt_eq s dd td hd hn
        have hc := c.tsubstFastAt_eq s dd (td + 3) hd (eq_addk 3 hn)
        have hxs := xs.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hz hc hxs ⊢
        rw [hC, hz, hc, hxs]; rfl
    | .cList a => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha ⊢; rw [ha]
    | .s1Rec C b l x => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have hb := b.tsubstFastAt_eq s dd td hd hn
        have hl := l.tsubstFastAt_eq s (dd + 1) td (eq_addk 1 hd) hn
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hb hl hx ⊢
        rw [TSub.dshift_liftN, hC, hb, hl, hx]; rfl
    | .merid a _ => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at ha ⊢; rw [ha]
    | .suspRec C nTerm sTerm m x => by
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have hnT := nTerm.tsubstFastAt_eq s dd td hd hn
        have hsT := sTerm.tsubstFastAt_eq s dd td hd hn
        have hm := m.tsubstFastAt_eq s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hnT hsT hm hx ⊢
        rw [TSub.dshift_liftN, hC, hnT, hsT, hm, hx]; rfl
    | .coeHit A _ _ b => by
        have hA := A.tsubstFastAt_eq s (dd + 1) td (eq_addk 1 hd) hn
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
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have hf := f.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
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
        have hC := C.tsubstFastAt_eq s dd (td + 2) hd (eq_addk 2 hn)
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
        have hC := C.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have hf := f.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have heq := eq.tsubstFastAt_eq s dd td hd hn
        have htr := tr.tsubstFastAt_eq s dd td hd hn
        have hx := x.tsubstFastAt_eq s dd td hd hn
        subst hd; subst hn; dsimp only [Tm.tsubstFastAt, Tm.tsubst] at hC hf heq htr hx ⊢
        rw [hC, hf, heq, htr, hx]; rfl
    | .cQuot a r => by
        have ha := a.tsubstFastAt_eq s dd td hd hn
        have hr := r.tsubstFastAt_eq s dd (td + 2) hd (eq_addk 2 hn)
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
        have hM := M.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have hfl := fl.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have hfr := fr.tsubstFastAt_eq s dd (td + 1) hd (eq_addk 1 hn)
        have hfg := fg.tsubstFastAt_eq s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)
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
def Ty.tsubstFast {d m n : Nat} (s : FastTSub d m n) (A : Ty d n) : Ty d m :=
  A.tsubstFastAt s 0 0 rfl rfl

/-- Zero-closure parallel term substitution on terms. -/
def Tm.tsubstFast {d m n : Nat} (s : FastTSub d m n) (t : Tm d n) : Tm d m :=
  t.tsubstFastAt s 0 0 rfl rfl

theorem Ty.tsubstFast_eq {d m n : Nat} (s : FastTSub d m n) (A : Ty d n) :
    A.tsubstFast s = A.tsubst s.toTSub :=
  A.tsubstFastAt_eq s 0 0 rfl rfl

theorem Tm.tsubstFast_eq {d m n : Nat} (s : FastTSub d m n) (t : Tm d n) :
    t.tsubstFast s = t.tsubst s.toTSub :=
  t.tsubstFastAt_eq s 0 0 rfl rfl

abbrev Ty.tsubst1Fast {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) : Ty d n :=
  A.tsubstFast (.single u)

abbrev Tm.tsubst1Fast {d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) : Tm d n :=
  t.tsubstFast (.single u)

abbrev Ty.tsubst2Fast {d n : Nat} (A : Ty d (n + 2)) (u1 u0 : Tm d n) : Ty d n :=
  A.tsubstFast (.pair2 u1 u0)

abbrev Tm.tsubst2Fast {d n : Nat} (t : Tm d (n + 2)) (u1 u0 : Tm d n) : Tm d n :=
  t.tsubstFast (.pair2 u1 u0)

abbrev Tm.tsubst3Fast {d n : Nat} (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) : Tm d n :=
  t.tsubstFast (.pair3 u2 u1 u0)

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
def peelApps {d n : Nat} : Tm d n → List (Tm d n) → Tm d n × List (Tm d n)
  | .app f u, acc => peelApps f (u :: acc)
  | head, acc => (head, acc)

/-- Re-apply a list of arguments to a head term. -/
def mkApps {d n : Nat} : Tm d n → List (Tm d n) → Tm d n
  | head, [] => head
  | head, u :: us => mkApps (.app head u) us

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

/-- Peel leading `.lam` binders against `args`, accumulating consumed arguments in `acc`
    and performing a single parallel `FastTSub.spine` substitution once done.
    Returns `none` iff 0 lambdas were peeled (`k = 0`). -/
def betaSpineStep {d n : Nat} :
    {k : Nat} → Tm d (n + k) → (acc : Array (Tm d n)) → acc.size = k →
    List (Tm d n) → Option (Tm d n × List (Tm d n))
  | k, body, acc, hlen, [] =>
      match k with
      | 0 => none
      | _ + 1 => some (body.tsubstFast (.spine acc hlen), [])
  | k, body, acc, hlen, u :: us =>
      match body with
      | .lam _ b => betaSpineStep (k := k + 1) b (acc.push u) (by simp [hlen]) us
      | _ =>
          match k with
          | 0 => none
          | _ + 1 => some (body.tsubstFast (.spine acc hlen), u :: us)

/-! ## 4. Zero-Closure Dimension Substitution (`FastDSub`, `dsubstFast`) -/

/-- Defunctionalized dimension substitution: single substitution or general `DSub` unifier. -/
inductive FastDSub : Nat → Nat → Type where
  | single {d : Nat} (r : Dim d) : FastDSub d (d + 1)
  | fn {k d : Nat} (σ : DSub k d) : FastDSub k d

def FastDSub.toDSub {k d : Nat} : FastDSub k d → DSub k d
  | .single r => DSub.single r
  | .fn σ => σ

def shiftDim {k0 : Nat} (dd : Nat) (r : Dim k0) : Dim (k0 + dd) :=
  match dd with
  | 0 => r
  | dd => r.dshiftAt 0 dd (Nat.le_refl _)

theorem shiftDim_eq {k0 : Nat} (dd : Nat) (r : Dim k0) :
    shiftDim dd r = r.subst (DSub.shiftAt 0 dd (Nat.le_refl _)) := by
  cases dd with
  | zero => simp only [shiftDim, DSub.shiftAt_zero_zero, Dim.subst_id]
  | succ dd => simp only [shiftDim, Dim.dshiftAt_eq]

def FastDSub.applyDim {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat)
    (hd : d0 + dd = d) (i : Fin d) : Dim (k0 + dd) :=
  if hlt : i.val < dd then
    .var ⟨i.val, by omega⟩
  else
    match s with
    | .single r =>
        if h0 : i.val = dd then shiftDim dd r
        else .var ⟨i.val - 1, by omega⟩
    | .fn σ =>
        shiftDim dd (σ ⟨i.val - dd, by omega⟩)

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
    | fn σ =>
        simp only [FastDSub.toDSub, shiftDim_eq]

def Dim.dsubstFastAt {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Dim d → Dim (k0 + dd)
  | .zero => .zero
  | .one => .one
  | .var i => s.applyDim dd hd i

theorem Dim.dsubstFastAt_eq {k0 d0 : Nat} (s : FastDSub k0 d0) (dd : Nat) :
    (r : Dim (d0 + dd)) → r.dsubstFastAt s dd rfl = r.subst (DSub.liftN dd s.toDSub)
  | .zero => rfl
  | .one => rfl
  | .var i => s.applyDim_eq dd i

def Cof.dsubstFastAt {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Cof d → Cof (k0 + dd)
  | .ceq r u => .ceq (r.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
  | .cor a b => .cor (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
  | .cand a b => .cand (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
  | .call a => .call (a.dsubstFastAt s (dd + 1) (eq_addk 1 hd))

theorem Cof.dsubstFastAt_eq {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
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
      have ha := a.dsubstFastAt_eq s (dd + 1) (eq_addk 1 hd)
      subst hd; dsimp only [Cof.dsubstFastAt, Cof.dsubst] at ha ⊢; rw [ha]; rfl

mutual
  def Ty.dsubstFastAt {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
      Ty d n → Ty (k0 + dd) n
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B => .sum (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd)
    | .pi A B => .pi (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd)
    | .sigma A B => .sigma (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd)
    | .pathP A a0 a1 =>
        .pathP (A.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd)
    | .u l => .u l
    | .el a => .el (a.dsubstFastAt s dd hd)
    | .glue φ T e B =>
        .glue (φ.dsubstFastAt s dd hd) (T.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd)
    | .list A => .list (A.dsubstFastAt s dd hd)
    | .s1 => .s1
    | .susp A => .susp (A.dsubstFastAt s dd hd)
    | .trunc A => .trunc (A.dsubstFastAt s dd hd)
    | .id A a0 a1 => .id (A.dsubstFastAt s dd hd) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd)
    | .quot A R => .quot (A.dsubstFastAt s dd hd) (R.dsubstFastAt s dd hd)
    | .pushout A B C f g =>
        .pushout (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd) (C.dsubstFastAt s dd hd)
          (f.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd)

  def Tm.dsubstFastAt {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
      Tm d n → Tm (k0 + dd) n
    | .var x => .var x
    | .const c ls => .const c ls
    | .emptyRec C t => .emptyRec (C.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 =>
        .boolRec (C.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
          (u0.dsubstFastAt s dd hd) (u1.dsubstFastAt s dd hd)
    | .zero => .zero
    | .natLit k => .natLit k
    | .succ t => .succ (t.dsubstFastAt s dd hd)
    | .natRec C z sTerm t =>
        .natRec (C.dsubstFastAt s dd hd) (z.dsubstFastAt s dd hd)
          (sTerm.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .inl t => .inl (t.dsubstFastAt s dd hd)
    | .inr t => .inr (t.dsubstFastAt s dd hd)
    | .sumRec C u v t =>
        .sumRec (C.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
          (v.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .lam A t => .lam (A.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .app f u => .app (f.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
    | .pair t u => .pair (t.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
    | .fst t => .fst (t.dsubstFastAt s dd hd)
    | .snd t => .snd (t.dsubstFastAt s dd hd)
    | .plam t => .plam (t.dsubstFastAt s (dd + 1) (eq_addk 1 hd))
    | .papp p r => .papp (p.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .abort => .abort
    | .split φ t ψ u =>
        .split (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
          (ψ.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
    | .com A r r' φ t b =>
        .com (A.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd)
          (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (b.dsubstFastAt s dd hd)
    | .fhcom A r r' φ t b =>
        .fhcom (A.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd)
          (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (b.dsubstFastAt s dd hd)
    | .ann t A => .ann (t.dsubstFastAt s dd hd) (A.dsubstFastAt s dd hd)
    | .cEmpty l => .cEmpty l
    | .cUnit l => .cUnit l
    | .cBool l => .cBool l
    | .cNat l => .cNat l
    | .cU l j => .cU l j
    | .cSum a b => .cSum (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
    | .cPi a b => .cPi (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
    | .cSigma a b => .cSigma (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
    | .cPathP a a0 a1 =>
        .cPathP (a.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd)
    | .cGlue φ t e b =>
        .cGlue (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
          (e.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
    | .lift a => .lift (a.dsubstFastAt s dd hd)
    | .glueTm φ T e B t a =>
        .glueTm (φ.dsubstFastAt s dd hd) (T.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd)
          (B.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd) (a.dsubstFastAt s dd hd)
    | .unglue φ e B g =>
        .unglue (φ.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd)
    | .nil => .nil
    | .cons h t => .cons (h.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .listRec C z c xs =>
        .listRec (C.dsubstFastAt s dd hd) (z.dsubstFastAt s dd hd)
          (c.dsubstFastAt s dd hd) (xs.dsubstFastAt s dd hd)
    | .cList a => .cList (a.dsubstFastAt s dd hd)
    | .base => .base
    | .loop r => .loop (r.dsubstFastAt s dd hd)
    | .s1Rec C b l x =>
        .s1Rec (C.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
          (l.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (x.dsubstFastAt s dd hd)
    | .cS1 l => .cS1 l
    | .north => .north
    | .south => .south
    | .merid a r => .merid (a.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.dsubstFastAt s dd hd) (nTerm.dsubstFastAt s dd hd)
          (sTerm.dsubstFastAt s dd hd) (m.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (x.dsubstFastAt s dd hd)
    | .coeHit A r r' b =>
        .coeHit (A.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (r.dsubstFastAt s dd hd)
          (r'.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
    | .cSusp a => .cSusp (a.dsubstFastAt s dd hd)
    | .inTrunc a => .inTrunc (a.dsubstFastAt s dd hd)
    | .squash x y r => .squash (x.dsubstFastAt s dd hd) (y.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .truncRec C f sq x =>
        .truncRec (C.dsubstFastAt s dd hd) (f.dsubstFastAt s dd hd)
          (sq.dsubstFastAt s dd hd) (x.dsubstFastAt s dd hd)
    | .cTrunc a => .cTrunc (a.dsubstFastAt s dd hd)
    | .idIn φ p => .idIn (φ.dsubstFastAt s dd hd) (p.dsubstFastAt s dd hd)
    | .idRec A a0 C dTerm e =>
        .idRec (A.dsubstFastAt s dd hd) (a0.dsubstFastAt s dd hd) (C.dsubstFastAt s dd hd)
          (dTerm.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd)
    | .cId a a0 a1 => .cId (a.dsubstFastAt s dd hd) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd)
    | .quotIn a => .quotIn (a.dsubstFastAt s dd hd)
    | .quotEq a0 a1 rel r =>
        .quotEq (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd) (rel.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .quotTrunc x y p q r s' =>
        .quotTrunc (x.dsubstFastAt s dd hd) (y.dsubstFastAt s dd hd)
          (p.dsubstFastAt s dd hd) (q.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) (s'.dsubstFastAt s dd hd)
    | .quotRec C f eq tr x =>
        .quotRec (C.dsubstFastAt s dd hd) (f.dsubstFastAt s dd hd)
          (eq.dsubstFastAt s dd hd) (tr.dsubstFastAt s dd hd) (x.dsubstFastAt s dd hd)
    | .cQuot a r => .cQuot (a.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .inlP a => .inlP (a.dsubstFastAt s dd hd)
    | .inrP b => .inrP (b.dsubstFastAt s dd hd)
    | .glueP f g c r =>
        .glueP (f.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd) (c.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (M.dsubstFastAt s dd hd) (fl.dsubstFastAt s dd hd) (fr.dsubstFastAt s dd hd)
          (fg.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (x.dsubstFastAt s dd hd)
    | .cPushout a b c f g =>
        .cPushout (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd) (c.dsubstFastAt s dd hd)
          (f.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd)
end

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
        have hA := A.dsubstFastAt_eq s (dd + 1) (eq_addk 1 hd)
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
        have ht := t.dsubstFastAt_eq s (dd + 1) (eq_addk 1 hd)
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
        have hA := A.dsubstFastAt_eq s (dd + 1) (eq_addk 1 hd)
        have ht := t.dsubstFastAt_eq s (dd + 1) (eq_addk 1 hd)
        have hb := b.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hA ht hb ⊢
        rw [r.dsubstFastAt_eq s dd, r'.dsubstFastAt_eq s dd, φ.dsubstFastAt_eq s dd rfl, hA, ht, hb]; rfl
    | .fhcom A r r' φ t b => by
        have hA := A.dsubstFastAt_eq s dd hd
        have ht := t.dsubstFastAt_eq s (dd + 1) (eq_addk 1 hd)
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
        have ha := a.dsubstFastAt_eq s (dd + 1) (eq_addk 1 hd)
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
        have hl := l.dsubstFastAt_eq s (dd + 1) (eq_addk 1 hd)
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hC hb hl hx ⊢; rw [hC, hb, hl, hx]; rfl
    | .merid a r => by
        have ha := a.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at ha ⊢; rw [r.dsubstFastAt_eq s dd, ha]
    | .suspRec C nTerm sTerm m x => by
        have hC := C.dsubstFastAt_eq s dd hd
        have hnT := nTerm.dsubstFastAt_eq s dd hd
        have hsT := sTerm.dsubstFastAt_eq s dd hd
        have hm := m.dsubstFastAt_eq s (dd + 1) (eq_addk 1 hd)
        have hx := x.dsubstFastAt_eq s dd hd
        subst hd; dsimp only [Tm.dsubstFastAt, Tm.dsubst] at hC hnT hsT hm hx ⊢; rw [hC, hnT, hsT, hm, hx]; rfl
    | .coeHit A r r' b => by
        have hA := A.dsubstFastAt_eq s (dd + 1) (eq_addk 1 hd)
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
        have hfg := fg.dsubstFastAt_eq s (dd + 1) (eq_addk 1 hd)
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

def Ty.dsubstFast {k d n : Nat} (s : FastDSub k d) (A : Ty d n) : Ty k n :=
  A.dsubstFastAt s 0 rfl

def Tm.dsubstFast {k d n : Nat} (s : FastDSub k d) (t : Tm d n) : Tm k n :=
  t.dsubstFastAt s 0 rfl

def Ctx.dsubstFast {k d : Nat} (s : FastDSub k d) : ∀ {n : Nat}, Ctx d n → Ctx k n
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => .snoc (Γ.dsubstFast s) (A.dsubstFast s)

abbrev Ty.dsubst1Fast {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) : Ty d n :=
  A.dsubstFast (.single r)

abbrev Tm.dsubst1Fast {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) : Tm d n :=
  t.dsubstFast (.single r)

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
      Feijoa.Syntax.Ctx.dsubstFast_eq, Feijoa.Syntax.FastDSub.toDSub] $[$loc]?)
