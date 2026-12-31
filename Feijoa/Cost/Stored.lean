import Feijoa.Cost.FailedTerms

/-!
# The size of a term as it is stored (`Feijoa.Cost.Stored`)

A program keeps a term once, however often it occurs inside another. `t.StoredIn k` says that `t` has at most
`k` different parts, so it fits in `k` nodes when equal parts are shared. `Tm.size` counts every occurrence.

`size_not_bounded_by_stored`: the difference can be exponential. `k + 1` stored nodes can have size `2 ^ k`, and
then one walk over the term takes at least `2 ^ k` steps. So a bound such as `5 * t.size` allows exponential time,
and does not count for terms that evaluation or extraction built (`docs/design/checker-cost.md`, "The rule").
-/

namespace Feijoa.Syntax

/-- A type or a term, with the numbers of its variables. -/
abbrev Part := (d : Nat) × (n : Nat) × (Ty d n ⊕ Tm d n)

mutual
  /-- A type and all types and terms inside it. -/
  def Ty.parts {d n : Nat} (A : Ty d n) : List Part := ⟨d, n, .inl A⟩ :: match A with
    | .leaf _ => []
    | .unOp _ A => A.parts
    | .sum A B => A.parts ++ B.parts
    | .binder _ A B => A.parts ++ B.parts
    | .pathP A a0 a1 => A.parts ++ a0.parts ++ a1.parts
    | .el a => a.parts
    | .glue _ T e B => T.parts ++ e.parts ++ B.parts
    | .id A a0 a1 => A.parts ++ a0.parts ++ a1.parts
    | .quot A R => A.parts ++ R.parts
    | .pushout A B C f g => A.parts ++ B.parts ++ C.parts ++ f.parts ++ g.parts

  /-- A term and all types and terms inside it. -/
  def Tm.parts {d n : Nat} (t : Tm d n) : List Part := ⟨d, n, .inr t⟩ :: match t with
    | .var _ => []
    | .const _ _ => []
    | .leaf _ => []
    | .unOp _ t => t.parts
    | .binOp _ a b => a.parts ++ b.parts
    | .cBinder _ a b => a.parts ++ b.parts
    | .dim1 _ t _ => t.parts
    | .triDim1 _ a b c _ => a.parts ++ b.parts ++ c.parts
    | .coeHit A _ _ b => A.parts ++ b.parts
    | .emptyRec C t => C.parts ++ t.parts
    | .boolRec C t u0 u1 => C.parts ++ t.parts ++ u0.parts ++ u1.parts
    | .natRec C z s t => C.parts ++ z.parts ++ s.parts ++ t.parts
    | .sumRec C u v t => C.parts ++ u.parts ++ v.parts ++ t.parts
    | .lam A t => A.parts ++ t.parts
    | .plam t => t.parts
    | .split _ t _ u => t.parts ++ u.parts
    | .com A _ _ _ t b => A.parts ++ t.parts ++ b.parts
    | .fhcom A _ _ _ t b => A.parts ++ t.parts ++ b.parts
    | .ann t A => t.parts ++ A.parts
    | .cPathP a a0 a1 => a.parts ++ a0.parts ++ a1.parts
    | .cGlue _ t e b => t.parts ++ e.parts ++ b.parts
    | .glueTm _ T e B t a => T.parts ++ e.parts ++ B.parts ++ t.parts ++ a.parts
    | .unglue _ e B g => e.parts ++ B.parts ++ g.parts
    | .listRec C z c xs => C.parts ++ z.parts ++ c.parts ++ xs.parts
    | .loop _ => []
    | .s1Rec C b l x => C.parts ++ b.parts ++ l.parts ++ x.parts
    | .squash x y _ => x.parts ++ y.parts
    | .truncRec C f sq x => C.parts ++ f.parts ++ sq.parts ++ x.parts
    | .idIn _ p => p.parts
    | .idRec A a0 C dT e => A.parts ++ a0.parts ++ C.parts ++ dT.parts ++ e.parts
    | .cId a a0 a1 => a.parts ++ a0.parts ++ a1.parts
    | .quotTrunc x y p q _ _ => x.parts ++ y.parts ++ p.parts ++ q.parts
    | .quotRec C f eq tr x => C.parts ++ f.parts ++ eq.parts ++ tr.parts ++ x.parts
    | .cQuot a r => a.parts ++ r.parts
    | .pushoutRec M fl fr fg x => M.parts ++ fl.parts ++ fr.parts ++ fg.parts ++ x.parts
    | .cPushout a b c f g => a.parts ++ b.parts ++ c.parts ++ f.parts ++ g.parts
end

/-- All parts of `t` are among `k` types and terms. -/
def Tm.StoredIn {d n : Nat} (t : Tm d n) (k : Nat) : Prop :=
  ∃ L : List Part, L.length ≤ k ∧ ∀ p ∈ t.parts, p ∈ L

/-- All parts of `A` are among `k` types and terms. -/
def Ty.StoredIn {d n : Nat} (A : Ty d n) (k : Nat) : Prop :=
  ∃ L : List Part, L.length ≤ k ∧ ∀ p ∈ A.parts, p ∈ L

/-- A pair of twice the same, `k` levels deep. -/
def Tm.twice : Nat → Tm 0 0
  | 0 => .leaf .tt
  | k + 1 => .binOp .pair (twice k) (twice k)

theorem Tm.twice_storedIn (k : Nat) : (twice k).StoredIn (k + 1) := by
  induction k with
  | zero => exact ⟨_, Nat.le_refl _, fun _ h => h⟩
  | succ k ih =>
    obtain ⟨L, hL, h⟩ := ih
    refine ⟨⟨0, 0, .inr (twice (k + 1))⟩ :: L, Nat.succ_le_succ hL, fun p hp => ?_⟩
    rw [twice, parts, List.mem_cons, List.mem_append, or_self] at hp
    exact List.mem_cons.2 (hp.imp id (h p))

theorem Tm.twice_steps (F : Extract.Fold) (k j : Nat) : 2 ^ k ≤ fold.steps F j (twice k) := by
  induction k with
  | zero => rw [twice]; unfold_steps; omega
  | succ k ih => rw [twice]; unfold_steps; rw [Nat.pow_succ]; omega

/-- For each `k` there is a term of `k + 1` stored nodes that takes at least `2 ^ k` steps to walk. -/
theorem Tm.size_not_bounded_by_stored (F : Extract.Fold) (k : Nat) :
    ∃ t : Tm 0 0, t.StoredIn (k + 1) ∧ 2 ^ k ≤ fold.steps F 0 t :=
  ⟨twice k, twice_storedIn k, twice_steps F k 0⟩

end Feijoa.Syntax
