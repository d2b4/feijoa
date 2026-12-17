import Feijoa.Syntax.FastSubst.Defs

/-!
# Counted `FastSubst` wrappers and a flat `Dim` comparison (`Feijoa.Syntax.FastSubst.Counted`, issue #124)

`MonadTick` versions of the one-line `FastSubst` shorthands, so that counted sources (the HIT and
cubical reducts and the extraction reducer, issue #124 row 2) can call the counted passes through
the same names production uses:
- `{Ty,Tm}.tshiftFastM`, `{Ty,Tm}.dshiftFastM`: `shiftDTM` at the cuts of `tshiftFast`/`dshiftFast`;
- `{Ty,Tm}.dsubstFastM`: `dsubstFastAtM` under no binder;
- `{Ty,Tm}.tsubstFastM`: `tsubstFastAtM` under no binder;
- `Cof.dshiftFastM`, `Cof.dsubst1FastM`: `Cof.dshiftAtM` and `Cof.dsubstFastAtM` at the cuts of
  `Cof.dshiftFast` and `Cof.dsubst1Fast`.

Each is the counted source of its production shorthand: run in `Id` it is that shorthand by
definition, and `Feijoa/Cost/Subst.lean` proves the counted run's value and count.

`Dim.beq` is a monomorphic `Bool` equality on dimensions. Unlike `decide (r = s)` through the
derived `DecidableEq` instance, it compares in constant time with no boxed `Decidable`, so the
cost audit accepts it as a flat helper (`Dim.beq_eq_decide` relates the two).
-/

namespace Feijoa.Syntax

/-- `Ty.tshiftFast`'s counted source: `shiftDTM` with term cut `0` and offset `1`. -/
@[specialize] def Ty.tshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) : m (Ty d (n + 1)) :=
  A.shiftDTM 0 0 (Nat.le_refl _) 0 1 (Nat.le_refl _)

/-- `Tm.tshiftFast`'s counted source. -/
@[specialize] def Tm.tshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (t : Tm d n) : m (Tm d (n + 1)) :=
  t.shiftDTM 0 0 (Nat.le_refl _) 0 1 (Nat.le_refl _)

/-- `Ty.dshiftFast`'s counted source: `shiftDTM` with dimension cut `0` and offset `1`. -/
@[specialize] def Ty.dshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) : m (Ty (d + 1) n) :=
  A.shiftDTM 0 1 (Nat.le_refl _) 0 0 (Nat.le_refl _)

/-- `Tm.dshiftFast`'s counted source. -/
@[specialize] def Tm.dshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (t : Tm d n) : m (Tm (d + 1) n) :=
  t.shiftDTM 0 1 (Nat.le_refl _) 0 0 (Nat.le_refl _)

/-- `Ty.dsubstFast`'s counted source: `dsubstFastAtM` under no binder. -/
@[specialize] def Ty.dsubstFastM {m : Type → Type} [Monad m] [MonadTick m] {k d n : Nat}
    (s : FastDSub k d) (A : Ty d n) : m (Ty k n) :=
  A.dsubstFastAtM s 0 rfl

/-- `Tm.dsubstFast`'s counted source. -/
@[specialize] def Tm.dsubstFastM {m : Type → Type} [Monad m] [MonadTick m] {k d n : Nat}
    (s : FastDSub k d) (t : Tm d n) : m (Tm k n) :=
  t.dsubstFastAtM s 0 rfl

/-- `Ty.tsubstFast`'s counted source: `tsubstFastAtM` under no binder. -/
@[specialize] def Ty.tsubstFastM {m : Type → Type} [Monad m] [MonadTick m] {d k n : Nat}
    (s : FastTSub d k n) (A : Ty d n) : m (Ty d k) :=
  A.tsubstFastAtM s 0 0 rfl rfl

/-- `Tm.tsubstFast`'s counted source. -/
@[specialize] def Tm.tsubstFastM {m : Type → Type} [Monad m] [MonadTick m] {d k n : Nat}
    (s : FastTSub d k n) (t : Tm d n) : m (Tm d k) :=
  t.tsubstFastAtM s 0 0 rfl rfl

/-- `Cof.dshiftFast`'s counted source: `Cof.dshiftAtM` with dimension cut `0` and offset `1`. -/
@[specialize] def Cof.dshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat}
    (a : Cof d) : m (Cof (d + 1)) :=
  a.dshiftAtM 0 1 (Nat.le_refl _)

/-- `Cof.dsubst1Fast`'s counted source: `Cof.dsubstFastAtM` with `.single r` under no binder. -/
@[specialize] def Cof.dsubst1FastM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat}
    (a : Cof (d + 1)) (r : Dim d) : m (Cof d) :=
  a.dsubstFastAtM (.single r) 0 rfl

theorem Ty.tshiftFastM_id {d n : Nat} (A : Ty d n) : Id.run A.tshiftFastM = A.tshiftFast := rfl
theorem Tm.tshiftFastM_id {d n : Nat} (t : Tm d n) : Id.run t.tshiftFastM = t.tshiftFast := rfl
theorem Ty.dshiftFastM_id {d n : Nat} (A : Ty d n) : Id.run A.dshiftFastM = A.dshiftFast := rfl
theorem Tm.dshiftFastM_id {d n : Nat} (t : Tm d n) : Id.run t.dshiftFastM = t.dshiftFast := rfl
theorem Ty.dsubstFastM_id {k d n : Nat} (s : FastDSub k d) (A : Ty d n) :
    Id.run (A.dsubstFastM s) = A.dsubstFast s := rfl
theorem Tm.dsubstFastM_id {k d n : Nat} (s : FastDSub k d) (t : Tm d n) :
    Id.run (t.dsubstFastM s) = t.dsubstFast s := rfl
theorem Ty.tsubstFastM_id {d k n : Nat} (s : FastTSub d k n) (A : Ty d n) :
    Id.run (A.tsubstFastM s) = A.tsubstFast s := rfl
theorem Tm.tsubstFastM_id {d k n : Nat} (s : FastTSub d k n) (t : Tm d n) :
    Id.run (t.tsubstFastM s) = t.tsubstFast s := rfl

theorem Cof.dshiftFastM_id {d : Nat} (a : Cof d) : Id.run a.dshiftFastM = a.dshiftFast := rfl
theorem Cof.dsubst1FastM_id {d : Nat} (a : Cof (d + 1)) (r : Dim d) :
    Id.run (a.dsubst1FastM r) = a.dsubst1Fast r := rfl

/-! ### The extraction reducer's other helpers (issue #124, row 2)

Counted sources for the remaining helpers that `Extract.extWhnfTm` calls. The extraction reducer's
production run (`extWhnfTmFast`/`extNormTyFast`, `Feijoa/Extract/Reduce/Defs.lean`) runs these
sources in `Id`; the helpers' own definitions stay for the kernel, the proofs and other callers.
Each `_id` theorem below shows the `Id` run of a source is that definition, and
`Feijoa/Cost/ExtractReduce.lean` proves each `Cost` run's value and count. -/

/-- `Tm.closedShiftFast`'s counted source. The three cases do not overlap, so no `Eq.ndrec_symm`
    cast appears (the catch-all `| d, n =>` after `| 0, 0 =>` in production compiles to one, which
    the cost audit reads as recursion). Like production, it returns a closed term unchanged at
    `d = n = 0` and shifts it in one `shiftDTM` pass otherwise. -/
@[specialize] def Tm.closedShiftFastM {m : Type → Type} [Monad m] [MonadTick m] :
    {d n : Nat} → Tm 0 0 → m (Tm d n)
  | 0, 0, t => pure t
  | d + 1, n, t => t.shiftDTM 0 0 (Nat.zero_le (d + 1)) 0 0 (Nat.zero_le n)
  | 0, n + 1, t => t.shiftDTM 0 0 (Nat.zero_le 0) 0 0 (Nat.zero_le (n + 1))

/-- `Sig.lookup`'s counted source: one step, a bounds-checked `Array` read. -/
@[specialize] def Sig.lookupM {m : Type → Type} [Monad m] [MonadTick m] (S : Sig) (c : DeclId) :
    m (Option Decl) := do
  MonadTick.tick
  if h : c < S.decls.size then pure (some S.decls[c]) else pure none

/-- `peelApps`'s counted source: one step per application node peeled, and one for the head. -/
@[specialize] def peelAppsM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat} :
    Tm d n → List (Tm d n) → m (Tm d n × List (Tm d n))
  | .app f u, acc => do MonadTick.tick; peelAppsM f (u :: acc)
  | head, acc => do MonadTick.tick; pure (head, acc)

/-- `mkApps`'s counted source: one step per argument re-applied, and one for the end. -/
@[specialize] def mkAppsM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat} :
    Tm d n → List (Tm d n) → m (Tm d n)
  | head, [] => do MonadTick.tick; pure head
  | head, u :: us => do MonadTick.tick; mkAppsM (.app head u) us

/-- `betaSpineStep`'s counted source: one step per argument it looks at, then the one parallel
    `FastTSub.spine` substitution through `Tm.tsubstFastM`. -/
@[specialize] def betaSpineStepM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat} :
    {k : Nat} → Tm d (n + k) → (acc : Array (Tm d n)) → acc.size = k →
    List (Tm d n) → m (Option (Tm d n × List (Tm d n)))
  | k, body, acc, hlen, [] => do
      MonadTick.tick
      match k with
      | 0 => pure none
      | _ + 1 => do
          let b ← body.tsubstFastM (.spine acc hlen)
          pure (some (b, []))
  | k, body, acc, hlen, u :: us => do
      MonadTick.tick
      match body with
      | .lam _ b => betaSpineStepM (k := k + 1) b (acc.push u) (by simp [hlen]) us
      | _ =>
          match k with
          | 0 => pure none
          | _ + 1 => do
              let b ← body.tsubstFastM (.spine acc hlen)
              pure (some (b, u :: us))

/-- `Tm.tsubst1Fast`'s counted source. -/
@[specialize] def Tm.tsubst1FastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (t : Tm d (n + 1)) (u : Tm d n) : m (Tm d n) :=
  t.tsubstFastM (.single u)

/-- `Tm.tsubst2Fast`'s counted source. -/
@[specialize] def Tm.tsubst2FastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (t : Tm d (n + 2)) (u1 u0 : Tm d n) : m (Tm d n) :=
  t.tsubstFastM (.pair2 u1 u0)

/-- `Tm.tsubst3Fast`'s counted source. -/
@[specialize] def Tm.tsubst3FastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) : m (Tm d n) :=
  t.tsubstFastM (.pair3 u2 u1 u0)

/-- `Tm.dsubst1Fast`'s counted source. -/
@[specialize] def Tm.dsubst1FastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (t : Tm (d + 1) n) (r : Dim d) : m (Tm d n) :=
  t.dsubstFastM (.single r)

theorem Tm.closedShiftFastM_id {d n : Nat} (t : Tm 0 0) :
    Id.run (t.closedShiftFastM (d := d) (n := n)) = t.closedShiftFast := by
  cases d <;> cases n <;> rfl

theorem Sig.lookupM_id (S : Sig) (c : DeclId) : Id.run (S.lookupM c) = S.lookup c := by
  simp only [Sig.lookupM, Sig.lookup]
  split
  · rename_i h; rw [Array.getElem?_eq_getElem h]; rfl
  · rename_i h; rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl

theorem peelAppsM_id {d n : Nat} : (t : Tm d n) → (acc : List (Tm d n)) →
    Id.run (peelAppsM t acc) = peelApps t acc
  | .app f u, acc => by simp only [peelAppsM, peelApps]; exact peelAppsM_id f (u :: acc)
  | .var _, _ | .const _ _, _ | .leaf _, _ | .unOp _ _, _ | .binOp .pair _ _, _
  | .binOp .cSum _ _, _ | .binOp .cons _ _, _ | .cBinder _ _ _, _ | .dim1 _ _ _, _
  | .triDim1 _ _ _ _ _, _ | .coeHit _ _ _ _, _ | .emptyRec _ _, _ | .boolRec _ _ _ _, _
  | .natRec _ _ _ _, _ | .sumRec _ _ _ _, _ | .lam _ _, _ | .plam _, _ | .split _ _ _ _, _
  | .com _ _ _ _ _ _, _ | .fhcom _ _ _ _ _ _, _ | .ann _ _, _ | .cPathP _ _ _, _
  | .cGlue _ _ _ _, _ | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _ | .listRec _ _ _ _, _
  | .loop _, _ | .s1Rec _ _ _ _, _ | .suspRec _ _ _ _ _, _ | .squash _ _ _, _
  | .truncRec _ _ _ _, _ | .idIn _ _, _ | .idRec _ _ _ _ _, _ | .cId _ _ _, _
  | .quotTrunc _ _ _ _ _ _, _ | .quotRec _ _ _ _ _, _ | .cQuot _ _, _
  | .pushoutRec _ _ _ _ _, _ | .cPushout _ _ _ _ _, _ => rfl

theorem mkAppsM_id {d n : Nat} : (head : Tm d n) → (us : List (Tm d n)) →
    Id.run (mkAppsM head us) = mkApps head us
  | _, [] => rfl
  | head, u :: us => by simp only [mkAppsM, mkApps]; exact mkAppsM_id (.app head u) us

theorem betaSpineStepM_id {d n : Nat} : {k : Nat} → (body : Tm d (n + k)) →
    (acc : Array (Tm d n)) → (hlen : acc.size = k) → (us : List (Tm d n)) →
    Id.run (betaSpineStepM body acc hlen us) = betaSpineStep body acc hlen us
  | k, _, _, _, [] => by cases k <;> rfl
  | k, body, acc, hlen, u :: us => by
      cases body
      case lam A b => exact betaSpineStepM_id (n := n) (k := k + 1) b (acc.push u) _ us
      all_goals (cases k <;> rfl)

theorem Tm.tsubst1FastM_id {d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) :
    Id.run (t.tsubst1FastM u) = t.tsubst1Fast u := rfl
theorem Tm.tsubst2FastM_id {d n : Nat} (t : Tm d (n + 2)) (u1 u0 : Tm d n) :
    Id.run (t.tsubst2FastM u1 u0) = t.tsubst2Fast u1 u0 := rfl
theorem Tm.tsubst3FastM_id {d n : Nat} (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) :
    Id.run (t.tsubst3FastM u2 u1 u0) = t.tsubst3Fast u2 u1 u0 := rfl
theorem Tm.dsubst1FastM_id {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) :
    Id.run (t.dsubst1FastM r) = t.dsubst1Fast r := rfl

/-- Constant-time `Bool` equality on dimensions: endpoints by constructor, variables by index. -/
def Dim.beq {d : Nat} : Dim d → Dim d → Bool
  | .zero, .zero => true
  | .one, .one => true
  | .var i, .var j => if i.val = j.val then true else false
  | _, _ => false

theorem Dim.beq_eq_decide {d : Nat} (r s : Dim d) : Dim.beq r s = decide (r = s) := by
  cases r <;> cases s <;> simp only [Dim.beq, reduceCtorEq, decide_false, decide_true,
    Dim.var.injEq, Fin.ext_iff]
  split <;> simp_all

end Feijoa.Syntax
