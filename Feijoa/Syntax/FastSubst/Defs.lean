module

public import Feijoa.Syntax.Subst

@[expose] public section

namespace Feijoa.Syntax

/-! ## 2. Combined Zero-Closure Single-Pass Shift (`shiftDT`) -/

def Dim.dshiftAt {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') : Dim d → Dim d'
  | .zero => .zero
  | .one => .one
  | .var i =>
      if h : i.val < dcut then .var ⟨i.val, by omega⟩
      else .var ⟨i.val + ddelta, by omega⟩


/-- Shift a cofibration's dimension variables at or above `dcut` by `ddelta`. -/
def Cof.dshiftAt {d d' : Nat}
    (dcut ddelta : Nat) (hd : d + ddelta ≤ d') : Cof d → Cof d'
  | .ceq r s => .ceq (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd)
  | .cor a b => .cor (a.dshiftAt dcut ddelta hd) (b.dshiftAt dcut ddelta hd)
  | .cand a b => .cand (a.dshiftAt dcut ddelta hd) (b.dshiftAt dcut ddelta hd)
  | .call a => .call (a.dshiftAt (dcut + 1) ddelta (by omega))


mutual
  /-- Shift a type's dimension variables at or above `dcut` by `ddelta` and its term variables at
      or above `tcut` by `tdelta`, in one pass. -/
  def Ty.shiftDT {d d' n n' : Nat}
      (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') : Ty d n → Ty d' n'
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B =>
        .sum
          (A.shiftDT dcut ddelta hd tcut tdelta hn)
          (B.shiftDT dcut ddelta hd tcut tdelta hn)
    | .pi A B =>
        .pi
          (A.shiftDT dcut ddelta hd tcut tdelta hn)
          (B.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
    | .sigma A B =>
        .sigma
          (A.shiftDT dcut ddelta hd tcut tdelta hn)
          (B.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
    | .pathP A a0 a1 =>
        .pathP
          (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
          (a0.shiftDT dcut ddelta hd tcut tdelta hn)
          (a1.shiftDT dcut ddelta hd tcut tdelta hn)
    | .u l => .u l
    | .el a => .el (a.shiftDT dcut ddelta hd tcut tdelta hn)
    | .glue φ T e B =>
        .glue
          (φ.dshiftAt dcut ddelta hd)
          (T.shiftDT dcut ddelta hd tcut tdelta hn)
          (e.shiftDT dcut ddelta hd tcut tdelta hn)
          (B.shiftDT dcut ddelta hd tcut tdelta hn)
    | .list A => .list (A.shiftDT dcut ddelta hd tcut tdelta hn)
    | .s1 => .s1
    | .trunc A => .trunc (A.shiftDT dcut ddelta hd tcut tdelta hn)
    | .id A a0 a1 =>
        .id
          (A.shiftDT dcut ddelta hd tcut tdelta hn)
          (a0.shiftDT dcut ddelta hd tcut tdelta hn)
          (a1.shiftDT dcut ddelta hd tcut tdelta hn)
    | .quot A R =>
        .quot
          (A.shiftDT dcut ddelta hd tcut tdelta hn)
          (R.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega))
    | .pushout A B C f g =>
        .pushout
          (A.shiftDT dcut ddelta hd tcut tdelta hn)
          (B.shiftDT dcut ddelta hd tcut tdelta hn)
          (C.shiftDT dcut ddelta hd tcut tdelta hn)
          (f.shiftDT dcut ddelta hd tcut tdelta hn)
          (g.shiftDT dcut ddelta hd tcut tdelta hn)

  /-- `Ty.shiftDT` for terms. -/
  def Tm.shiftDT {d d' n n' : Nat}
      (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') : Tm d n → Tm d' n'
    | .var x =>
        if h : x.val < tcut then .var ⟨x.val, by omega⟩ else .var ⟨x.val + tdelta, by omega⟩
    | .const c ls => .const c ls
    | .emptyRec C t =>
        .emptyRec
          (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (t.shiftDT dcut ddelta hd tcut tdelta hn)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 =>
        .boolRec
          (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (t.shiftDT dcut ddelta hd tcut tdelta hn)
          (u0.shiftDT dcut ddelta hd tcut tdelta hn)
          (u1.shiftDT dcut ddelta hd tcut tdelta hn)
    | .zero => .zero
    | .natLit k => .natLit k
    | .succ t => .succ (t.shiftDT dcut ddelta hd tcut tdelta hn)
    | .natRec C z s t =>
        .natRec
          (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (z.shiftDT dcut ddelta hd tcut tdelta hn)
          (s.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega))
          (t.shiftDT dcut ddelta hd tcut tdelta hn)
    | .inl t => .inl (t.shiftDT dcut ddelta hd tcut tdelta hn)
    | .inr t => .inr (t.shiftDT dcut ddelta hd tcut tdelta hn)
    | .sumRec C u v t =>
        .sumRec
          (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (u.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (v.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (t.shiftDT dcut ddelta hd tcut tdelta hn)
    | .lam A t =>
        .lam
          (A.shiftDT dcut ddelta hd tcut tdelta hn)
          (t.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
    | .app f u =>
        .app
          (f.shiftDT dcut ddelta hd tcut tdelta hn)
          (u.shiftDT dcut ddelta hd tcut tdelta hn)
    | .pair t u =>
        .pair
          (t.shiftDT dcut ddelta hd tcut tdelta hn)
          (u.shiftDT dcut ddelta hd tcut tdelta hn)
    | .fst t => .fst (t.shiftDT dcut ddelta hd tcut tdelta hn)
    | .snd t => .snd (t.shiftDT dcut ddelta hd tcut tdelta hn)
    | .plam t => .plam (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
    | .papp p r => .papp (p.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd)
    | .abort => .abort
    | .split φ t ψ u =>
        .split
          (φ.dshiftAt dcut ddelta hd)
          (t.shiftDT dcut ddelta hd tcut tdelta hn)
          (ψ.dshiftAt dcut ddelta hd)
          (u.shiftDT dcut ddelta hd tcut tdelta hn)
    | .com A r r' φ t b =>
        .com
          (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
          (r.dshiftAt dcut ddelta hd)
          (r'.dshiftAt dcut ddelta hd)
          (φ.dshiftAt dcut ddelta hd)
          (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
          (b.shiftDT dcut ddelta hd tcut tdelta hn)
    | .fhcom A r r' φ t b =>
        .fhcom
          (A.shiftDT dcut ddelta hd tcut tdelta hn)
          (r.dshiftAt dcut ddelta hd)
          (r'.dshiftAt dcut ddelta hd)
          (φ.dshiftAt dcut ddelta hd)
          (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
          (b.shiftDT dcut ddelta hd tcut tdelta hn)
    | .ann t A =>
        .ann
          (t.shiftDT dcut ddelta hd tcut tdelta hn)
          (A.shiftDT dcut ddelta hd tcut tdelta hn)
    | .cEmpty l => .cEmpty l
    | .cUnit l => .cUnit l
    | .cBool l => .cBool l
    | .cNat l => .cNat l
    | .cU l j => .cU l j
    | .cSum a b =>
        .cSum
          (a.shiftDT dcut ddelta hd tcut tdelta hn)
          (b.shiftDT dcut ddelta hd tcut tdelta hn)
    | .cPi a b =>
        .cPi
          (a.shiftDT dcut ddelta hd tcut tdelta hn)
          (b.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
    | .cSigma a b =>
        .cSigma
          (a.shiftDT dcut ddelta hd tcut tdelta hn)
          (b.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
    | .cPathP a a0 a1 =>
        .cPathP
          (a.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
          (a0.shiftDT dcut ddelta hd tcut tdelta hn)
          (a1.shiftDT dcut ddelta hd tcut tdelta hn)
    | .cGlue φ t e b =>
        .cGlue
          (φ.dshiftAt dcut ddelta hd)
          (t.shiftDT dcut ddelta hd tcut tdelta hn)
          (e.shiftDT dcut ddelta hd tcut tdelta hn)
          (b.shiftDT dcut ddelta hd tcut tdelta hn)
    | .lift a => .lift (a.shiftDT dcut ddelta hd tcut tdelta hn)
    | .glueTm φ T e B t a =>
        .glueTm
          (φ.dshiftAt dcut ddelta hd)
          (T.shiftDT dcut ddelta hd tcut tdelta hn)
          (e.shiftDT dcut ddelta hd tcut tdelta hn)
          (B.shiftDT dcut ddelta hd tcut tdelta hn)
          (t.shiftDT dcut ddelta hd tcut tdelta hn)
          (a.shiftDT dcut ddelta hd tcut tdelta hn)
    | .unglue φ e B g =>
        .unglue
          (φ.dshiftAt dcut ddelta hd)
          (e.shiftDT dcut ddelta hd tcut tdelta hn)
          (B.shiftDT dcut ddelta hd tcut tdelta hn)
          (g.shiftDT dcut ddelta hd tcut tdelta hn)
    | .nil => .nil
    | .cons h t =>
        .cons
          (h.shiftDT dcut ddelta hd tcut tdelta hn)
          (t.shiftDT dcut ddelta hd tcut tdelta hn)
    | .listRec C z c xs =>
        .listRec
          (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (z.shiftDT dcut ddelta hd tcut tdelta hn)
          (c.shiftDT dcut ddelta hd (tcut + 3) tdelta (by omega))
          (xs.shiftDT dcut ddelta hd tcut tdelta hn)
    | .cList a => .cList (a.shiftDT dcut ddelta hd tcut tdelta hn)
    | .base => .base
    | .loop r => .loop (r.dshiftAt dcut ddelta hd)
    | .s1Rec C b l x =>
        .s1Rec
          (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (b.shiftDT dcut ddelta hd tcut tdelta hn)
          (l.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
          (x.shiftDT dcut ddelta hd tcut tdelta hn)
    | .cS1 l => .cS1 l
    | .coeHit A r r' b =>
        .coeHit
          (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn)
          (r.dshiftAt dcut ddelta hd)
          (r'.dshiftAt dcut ddelta hd)
          (b.shiftDT dcut ddelta hd tcut tdelta hn)
    | .inTrunc a => .inTrunc (a.shiftDT dcut ddelta hd tcut tdelta hn)
    | .squash x y r =>
        .squash
          (x.shiftDT dcut ddelta hd tcut tdelta hn)
          (y.shiftDT dcut ddelta hd tcut tdelta hn)
          (r.dshiftAt dcut ddelta hd)
    | .truncRec C f sq x =>
        .truncRec
          (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (f.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (sq.shiftDT dcut ddelta hd tcut tdelta hn)
          (x.shiftDT dcut ddelta hd tcut tdelta hn)
    | .cTrunc a => .cTrunc (a.shiftDT dcut ddelta hd tcut tdelta hn)
    | .idIn φ p => .idIn (φ.dshiftAt dcut ddelta hd) (p.shiftDT dcut ddelta hd tcut tdelta hn)
    | .idRec A a0 C dTerm e =>
        .idRec
          (A.shiftDT dcut ddelta hd tcut tdelta hn)
          (a0.shiftDT dcut ddelta hd tcut tdelta hn)
          (C.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega))
          (dTerm.shiftDT dcut ddelta hd tcut tdelta hn)
          (e.shiftDT dcut ddelta hd tcut tdelta hn)
    | .cId a a0 a1 =>
        .cId
          (a.shiftDT dcut ddelta hd tcut tdelta hn)
          (a0.shiftDT dcut ddelta hd tcut tdelta hn)
          (a1.shiftDT dcut ddelta hd tcut tdelta hn)
    | .quotIn a => .quotIn (a.shiftDT dcut ddelta hd tcut tdelta hn)
    | .quotEq a0 a1 rel r =>
        .quotEq
          (a0.shiftDT dcut ddelta hd tcut tdelta hn)
          (a1.shiftDT dcut ddelta hd tcut tdelta hn)
          (rel.shiftDT dcut ddelta hd tcut tdelta hn)
          (r.dshiftAt dcut ddelta hd)
    | .quotTrunc x y p q r s =>
        .quotTrunc
          (x.shiftDT dcut ddelta hd tcut tdelta hn)
          (y.shiftDT dcut ddelta hd tcut tdelta hn)
          (p.shiftDT dcut ddelta hd tcut tdelta hn)
          (q.shiftDT dcut ddelta hd tcut tdelta hn)
          (r.dshiftAt dcut ddelta hd)
          (s.dshiftAt dcut ddelta hd)
    | .quotRec C f eq tr x =>
        .quotRec
          (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (f.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (eq.shiftDT dcut ddelta hd tcut tdelta hn)
          (tr.shiftDT dcut ddelta hd tcut tdelta hn)
          (x.shiftDT dcut ddelta hd tcut tdelta hn)
    | .cQuot a r =>
        .cQuot
          (a.shiftDT dcut ddelta hd tcut tdelta hn)
          (r.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega))
    | .inlP a => .inlP (a.shiftDT dcut ddelta hd tcut tdelta hn)
    | .inrP b => .inrP (b.shiftDT dcut ddelta hd tcut tdelta hn)
    | .glueP f g c r =>
        .glueP
          (f.shiftDT dcut ddelta hd tcut tdelta hn)
          (g.shiftDT dcut ddelta hd tcut tdelta hn)
          (c.shiftDT dcut ddelta hd tcut tdelta hn)
          (r.dshiftAt dcut ddelta hd)
    | .pushoutRec M fl fr fg x =>
        .pushoutRec
          (M.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (fl.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (fr.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega))
          (fg.shiftDT (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega))
          (x.shiftDT dcut ddelta hd tcut tdelta hn)
    | .cPushout a b c f g =>
        .cPushout
          (a.shiftDT dcut ddelta hd tcut tdelta hn)
          (b.shiftDT dcut ddelta hd tcut tdelta hn)
          (c.shiftDT dcut ddelta hd tcut tdelta hn)
          (f.shiftDT dcut ddelta hd tcut tdelta hn)
          (g.shiftDT dcut ddelta hd tcut tdelta hn)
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


/-- Which number the variable `x` has among those with a bit in `b`: how many bits are below its own. -/
def rank : (b x : Nat) → Nat
  | _, 0 => 0
  | b, x + 1 => rank (b / 2) x + b % 2

/-- `acc + rank (w + b * 2 ^ r) x`. A number above `2 ^ 63` is an object of its own, and halving one for each variable
    made a look-up slow under hundreds of variables. So `w` holds the next `r` bits, and 31 more when they are used up.
    It is not more because Lean compiles a literal above `2 ^ 32` to a text that is read at each use. -/
def rankFrom (acc w r b : Nat) : (x : Nat) → Nat
  | 0 => acc
  | x + 1 =>
      match r with
      | 0 => rankFrom (acc + b % 2147483648 % 2) (b % 2147483648 / 2) 30 (b / 2147483648) x
      | r + 1 => rankFrom (acc + w % 2) (w / 2) r b x

theorem rankFrom_eq : ∀ (x acc w r b : Nat), w < 2 ^ r → rankFrom acc w r b x = acc + rank (w + b * 2 ^ r) x
  | 0, _, _, _, _, _ => rfl
  | x + 1, acc, w, 0, b, h => by
      unfold rankFrom rank
      dsimp only
      rw [rankFrom_eq x _ _ _ _ (by omega)]
      have h1 : b % 2147483648 / 2 + b / 2147483648 * 2 ^ 30 = (w + b * 2 ^ 0) / 2 := by omega
      have h2 : b % 2147483648 % 2 = (w + b * 2 ^ 0) % 2 := by omega
      rw [h1, h2, Nat.add_assoc, Nat.add_comm (_ % 2)]
  | x + 1, acc, w, r + 1, b, h => by
      unfold rankFrom rank
      dsimp only
      have h0 : b * 2 ^ (r + 1) = 2 * (b * 2 ^ r) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
      rw [Nat.pow_succ] at h
      rw [rankFrom_eq x _ _ _ _ (by omega), h0]
      have h1 : w / 2 + b * 2 ^ r = (w + 2 * (b * 2 ^ r)) / 2 := by omega
      have h2 : w % 2 = (w + 2 * (b * 2 ^ r)) % 2 := by omega
      rw [h1, h2, Nat.add_assoc, Nat.add_comm (_ % 2)]

/-- `rank`, as the program computes it. -/
def rankFast (b x : Nat) : Nat := rankFrom 0 0 0 b x

theorem rankFast_eq (b x : Nat) : rankFast b x = rank b x := by
  rw [rankFast, rankFrom_eq _ _ _ _ _ Nat.one_pos, Nat.zero_add, Nat.zero_add, Nat.pow_zero, Nat.mul_one]

/-- Give the variables with a bit in `b` new numbers below `m`, in the same order. For the others there is `tt`. -/
def TSub.pick {d n : Nat} (b m : Nat) : TSub d m n := fun x =>
  if h : rank b x < m then .var ⟨rank b x, h⟩ else .tt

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
  | inTruncSub {d n : Nat} : FastTSub d (n + 1) (n + 1)
  | quotInSub {d n : Nat} : FastTSub d (n + 1) (n + 1)
  /-- `0 ↦ u`, `x + 1 ↦ x + 1 + k`: the eliminator-premise substitutions `TSub.truncSquash`,
      `TSub.quotEqSub`, `TSub.quotSetP`/`quotSetQ`, `TSub.quotTruncSub` and the renamings
      `TRen.quotEqL`/`quotEqR`/`quotSetX`/`quotSetY` (issue #125). -/
  | head {d n : Nat} (k : Nat) (u : Tm d (n + k + 1)) : FastTSub d (n + k + 1) (n + 1)
  /-- `TSub.pick`. -/
  | pick {d m n : Nat} (b : Nat) : FastTSub d m n
  | spine {d m k : Nat} (args : Array (Tm d m)) (hlen : args.size = k) : FastTSub d m (m + k)


/-- Shift a substituted term under `dd` dimension and `td` term binders; the identity at `(0, 0)`. -/
def shiftTerm {d0 m0 d : Nat} (dd td : Nat)
    (hd : d0 + dd = d) (u : Tm d0 m0) : Tm d (m0 + td) :=
  match dd with
  | 0 =>
      match td with
      | 0 => (hd ▸ u)
      | td + 1 => u.shiftDT 0 0 (by omega) 0 (td + 1) (Nat.le_refl _)
  | dd + 1 => u.shiftDT 0 (dd + 1) (by omega) 0 td (Nat.le_refl _)


/-- Apply a `FastTSub` to a variable under `dd` dimension and `td` term binders. -/
def FastTSub.applyVar {d0 m0 n0 d n : Nat}
    (s : FastTSub d0 m0 n0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : n0 + td = n) (x : Fin n) : Tm d (m0 + td) :=
  if hlt : x.val < td then
    (.var ⟨x.val, by omega⟩)
  else
    match s with
    | .single u =>
        if h0 : x.val = td then shiftTerm dd td hd u
        else (.var ⟨x.val - 1, by omega⟩)
    | .pair2 u1 u0 =>
        if h0 : x.val = td then shiftTerm dd td hd u0
        else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
        else (.var ⟨x.val - 2, by omega⟩)
    | .pair3 u2 u1 u0 =>
        if h0 : x.val = td then shiftTerm dd td hd u0
        else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
        else if h2 : x.val = td + 2 then shiftTerm dd td hd u2
        else (.var ⟨x.val - 3, by omega⟩)
    | .replace0 u =>
        if h0 : x.val = td then shiftTerm dd td hd u
        else (.var ⟨x.val, by omega⟩)
    | .natStep =>
        if h0 : x.val = td then (.succ (.var ⟨td + 1, by omega⟩))
        else (.var ⟨x.val + 1, by omega⟩)
    | .listStep =>
        if h0 : x.val = td then (.cons (.var ⟨td + 2, by omega⟩) (.var ⟨td + 1, by omega⟩))
        else (.var ⟨x.val + 2, by omega⟩)
    | .inlSub =>
        if h0 : x.val = td then (.inl (.var ⟨td, by omega⟩))
        else (.var ⟨x.val, by omega⟩)
    | .inrSub =>
        if h0 : x.val = td then (.inr (.var ⟨td, by omega⟩))
        else (.var ⟨x.val, by omega⟩)
    | .inTruncSub =>
        if h0 : x.val = td then (.inTrunc (.var ⟨td, by omega⟩))
        else (.var ⟨x.val, by omega⟩)
    | .quotInSub =>
        if h0 : x.val = td then (.quotIn (.var ⟨td, by omega⟩))
        else (.var ⟨x.val, by omega⟩)
    | .head k u =>
        if h0 : x.val = td then shiftTerm dd td hd u
        else (.var ⟨x.val + k, by omega⟩)
    | .pick b =>
        let y := rankFast b (x.val - td)
        if h : y < m0 then .var ⟨y + td, by omega⟩ else .tt
    | .spine args hlen =>
        let k := args.size
        if hsp : x.val < td + k then
          shiftTerm dd td hd (args[td + k - 1 - x.val]'(by omega))
        else (.var ⟨x.val - k, by omega⟩)


theorem eq_addk {a b : Nat} (k : Nat) (h : a = b) : a + k = b + k := congrArg (· + k) h

mutual
  /-- Term substitution on a type under `dd` dimension and `td` term binders, in one pass that
      shifts each substituted term once, where it lands (`FastTSub.applyVar`). -/
  def Ty.tsubstFastAt {d0 m0 n0 d n : Nat}
      (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      Ty d n → Ty d (m0 + td)
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B => .sum (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn)
    | .pi A B => .pi (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd (td + 1) hd (by omega))
    | .sigma A B =>
        .sigma
          (A.tsubstFastAt s dd td hd hn)
          (B.tsubstFastAt s dd (td + 1) hd (by omega))
    | .pathP A a0 a1 =>
        .pathP
          (A.tsubstFastAt s (dd + 1) td (by omega) hn)
          (a0.tsubstFastAt s dd td hd hn)
          (a1.tsubstFastAt s dd td hd hn)
    | .u l => .u l
    | .el a => .el (a.tsubstFastAt s dd td hd hn)
    | .glue φ T e B =>
        .glue
          φ
          (T.tsubstFastAt s dd td hd hn)
          (e.tsubstFastAt s dd td hd hn)
          (B.tsubstFastAt s dd td hd hn)
    | .list A => .list (A.tsubstFastAt s dd td hd hn)
    | .s1 => .s1
    | .trunc A => .trunc (A.tsubstFastAt s dd td hd hn)
    | .id A a0 a1 =>
        .id
          (A.tsubstFastAt s dd td hd hn)
          (a0.tsubstFastAt s dd td hd hn)
          (a1.tsubstFastAt s dd td hd hn)
    | .quot A R => .quot (A.tsubstFastAt s dd td hd hn) (R.tsubstFastAt s dd (td + 2) hd (by omega))
    | .pushout A B C f g =>
        .pushout
          (A.tsubstFastAt s dd td hd hn)
          (B.tsubstFastAt s dd td hd hn)
          (C.tsubstFastAt s dd td hd hn)
          (f.tsubstFastAt s dd td hd hn)
          (g.tsubstFastAt s dd td hd hn)

  /-- `Ty.tsubstFastAt` for terms. -/
  def Tm.tsubstFastAt {d0 m0 n0 d n : Nat}
      (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      Tm d n → Tm d (m0 + td)
    | .var x => s.applyVar dd td hd hn x
    | .const c ls => .const c ls
    | .emptyRec C t =>
        .emptyRec
          (C.tsubstFastAt s dd (td + 1) hd (by omega))
          (t.tsubstFastAt s dd td hd hn)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 =>
        .boolRec
          (C.tsubstFastAt s dd (td + 1) hd (by omega))
          (t.tsubstFastAt s dd td hd hn)
          (u0.tsubstFastAt s dd td hd hn)
          (u1.tsubstFastAt s dd td hd hn)
    | .zero => .zero
    | .natLit k => .natLit k
    | .succ t => .succ (t.tsubstFastAt s dd td hd hn)
    | .natRec C z sTerm t =>
        .natRec
          (C.tsubstFastAt s dd (td + 1) hd (by omega))
          (z.tsubstFastAt s dd td hd hn)
          (sTerm.tsubstFastAt s dd (td + 2) hd (by omega))
          (t.tsubstFastAt s dd td hd hn)
    | .inl t => .inl (t.tsubstFastAt s dd td hd hn)
    | .inr t => .inr (t.tsubstFastAt s dd td hd hn)
    | .sumRec C u v t =>
        .sumRec
          (C.tsubstFastAt s dd (td + 1) hd (by omega))
          (u.tsubstFastAt s dd (td + 1) hd (by omega))
          (v.tsubstFastAt s dd (td + 1) hd (by omega))
          (t.tsubstFastAt s dd td hd hn)
    | .lam A t => .lam (A.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd (td + 1) hd (by omega))
    | .app f u => .app (f.tsubstFastAt s dd td hd hn) (u.tsubstFastAt s dd td hd hn)
    | .pair t u => .pair (t.tsubstFastAt s dd td hd hn) (u.tsubstFastAt s dd td hd hn)
    | .fst t => .fst (t.tsubstFastAt s dd td hd hn)
    | .snd t => .snd (t.tsubstFastAt s dd td hd hn)
    | .plam t => .plam (t.tsubstFastAt s (dd + 1) td (by omega) hn)
    | .papp p r => .papp (p.tsubstFastAt s dd td hd hn) r
    | .abort => .abort
    | .split φ t ψ u => .split φ (t.tsubstFastAt s dd td hd hn) ψ (u.tsubstFastAt s dd td hd hn)
    | .com A r r' φ t b =>
        .com
          (A.tsubstFastAt s (dd + 1) td (by omega) hn)
          r
          r'
          φ
          (t.tsubstFastAt s (dd + 1) td (by omega) hn)
          (b.tsubstFastAt s dd td hd hn)
    | .fhcom A r r' φ t b =>
        .fhcom
          (A.tsubstFastAt s dd td hd hn)
          r
          r'
          φ
          (t.tsubstFastAt s (dd + 1) td (by omega) hn)
          (b.tsubstFastAt s dd td hd hn)
    | .ann t A => .ann (t.tsubstFastAt s dd td hd hn) (A.tsubstFastAt s dd td hd hn)
    | .cEmpty l => .cEmpty l
    | .cUnit l => .cUnit l
    | .cBool l => .cBool l
    | .cNat l => .cNat l
    | .cU l j => .cU l j
    | .cSum a b => .cSum (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd td hd hn)
    | .cPi a b => .cPi (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd (td + 1) hd (by omega))
    | .cSigma a b =>
        .cSigma
          (a.tsubstFastAt s dd td hd hn)
          (b.tsubstFastAt s dd (td + 1) hd (by omega))
    | .cPathP a a0 a1 =>
        .cPathP
          (a.tsubstFastAt s (dd + 1) td (by omega) hn)
          (a0.tsubstFastAt s dd td hd hn)
          (a1.tsubstFastAt s dd td hd hn)
    | .cGlue φ t e b =>
        .cGlue
          φ
          (t.tsubstFastAt s dd td hd hn)
          (e.tsubstFastAt s dd td hd hn)
          (b.tsubstFastAt s dd td hd hn)
    | .lift a => .lift (a.tsubstFastAt s dd td hd hn)
    | .glueTm φ T e B t a =>
        .glueTm
          φ
          (T.tsubstFastAt s dd td hd hn)
          (e.tsubstFastAt s dd td hd hn)
          (B.tsubstFastAt s dd td hd hn)
          (t.tsubstFastAt s dd td hd hn)
          (a.tsubstFastAt s dd td hd hn)
    | .unglue φ e B g =>
        .unglue
          φ
          (e.tsubstFastAt s dd td hd hn)
          (B.tsubstFastAt s dd td hd hn)
          (g.tsubstFastAt s dd td hd hn)
    | .nil => .nil
    | .cons h t => .cons (h.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd td hd hn)
    | .listRec C z c xs =>
        .listRec
          (C.tsubstFastAt s dd (td + 1) hd (by omega))
          (z.tsubstFastAt s dd td hd hn)
          (c.tsubstFastAt s dd (td + 3) hd (by omega))
          (xs.tsubstFastAt s dd td hd hn)
    | .cList a => .cList (a.tsubstFastAt s dd td hd hn)
    | .base => .base
    | .loop r => .loop r
    | .s1Rec C b l x =>
        .s1Rec
          (C.tsubstFastAt s dd (td + 1) hd (by omega))
          (b.tsubstFastAt s dd td hd hn)
          (l.tsubstFastAt s (dd + 1) td (by omega) hn)
          (x.tsubstFastAt s dd td hd hn)
    | .cS1 l => .cS1 l
    | .coeHit A r r' b =>
        .coeHit
          (A.tsubstFastAt s (dd + 1) td (by omega) hn)
          r
          r'
          (b.tsubstFastAt s dd td hd hn)
    | .inTrunc a => .inTrunc (a.tsubstFastAt s dd td hd hn)
    | .squash x y r => .squash (x.tsubstFastAt s dd td hd hn) (y.tsubstFastAt s dd td hd hn) r
    | .truncRec C f sq x =>
        .truncRec
          (C.tsubstFastAt s dd (td + 1) hd (by omega))
          (f.tsubstFastAt s dd (td + 1) hd (by omega))
          (sq.tsubstFastAt s dd td hd hn)
          (x.tsubstFastAt s dd td hd hn)
    | .cTrunc a => .cTrunc (a.tsubstFastAt s dd td hd hn)
    | .idIn φ p => .idIn φ (p.tsubstFastAt s dd td hd hn)
    | .idRec A a0 C dTerm e =>
        .idRec
          (A.tsubstFastAt s dd td hd hn)
          (a0.tsubstFastAt s dd td hd hn)
          (C.tsubstFastAt s dd (td + 2) hd (by omega))
          (dTerm.tsubstFastAt s dd td hd hn)
          (e.tsubstFastAt s dd td hd hn)
    | .cId a a0 a1 =>
        .cId
          (a.tsubstFastAt s dd td hd hn)
          (a0.tsubstFastAt s dd td hd hn)
          (a1.tsubstFastAt s dd td hd hn)
    | .quotIn a => .quotIn (a.tsubstFastAt s dd td hd hn)
    | .quotEq a0 a1 rel r =>
        .quotEq
          (a0.tsubstFastAt s dd td hd hn)
          (a1.tsubstFastAt s dd td hd hn)
          (rel.tsubstFastAt s dd td hd hn)
          r
    | .quotTrunc x y p q r s' =>
        .quotTrunc
          (x.tsubstFastAt s dd td hd hn)
          (y.tsubstFastAt s dd td hd hn)
          (p.tsubstFastAt s dd td hd hn)
          (q.tsubstFastAt s dd td hd hn)
          r
          s'
    | .quotRec C f eq tr x =>
        .quotRec
          (C.tsubstFastAt s dd (td + 1) hd (by omega))
          (f.tsubstFastAt s dd (td + 1) hd (by omega))
          (eq.tsubstFastAt s dd td hd hn)
          (tr.tsubstFastAt s dd td hd hn)
          (x.tsubstFastAt s dd td hd hn)
    | .cQuot a r =>
        .cQuot
          (a.tsubstFastAt s dd td hd hn)
          (r.tsubstFastAt s dd (td + 2) hd (by omega))
    | .inlP a => .inlP (a.tsubstFastAt s dd td hd hn)
    | .inrP b => .inrP (b.tsubstFastAt s dd td hd hn)
    | .glueP f g c r =>
        .glueP
          (f.tsubstFastAt s dd td hd hn)
          (g.tsubstFastAt s dd td hd hn)
          (c.tsubstFastAt s dd td hd hn)
          r
    | .pushoutRec M fl fr fg x =>
        .pushoutRec
          (M.tsubstFastAt s dd (td + 1) hd (by omega))
          (fl.tsubstFastAt s dd (td + 1) hd (by omega))
          (fr.tsubstFastAt s dd (td + 1) hd (by omega))
          (fg.tsubstFastAt s (dd + 1) (td + 1) (by omega) (by omega))
          (x.tsubstFastAt s dd td hd hn)
    | .cPushout a b c f g =>
        .cPushout
          (a.tsubstFastAt s dd td hd hn)
          (b.tsubstFastAt s dd td hd hn)
          (c.tsubstFastAt s dd td hd hn)
          (f.tsubstFastAt s dd td hd hn)
          (g.tsubstFastAt s dd td hd hn)
end


def Ty.tsubstFast {d m n : Nat} (s : FastTSub d m n) (A : Ty d n) : Ty d m :=
  A.tsubstFastAt s 0 0 rfl rfl

/-- Zero-closure parallel term substitution on terms. -/
def Tm.tsubstFast {d m n : Nat} (s : FastTSub d m n) (t : Tm d n) : Tm d m :=
  t.tsubstFastAt s 0 0 rfl rfl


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


def peelApps {d n : Nat} : Tm d n → List (Tm d n) → Tm d n × List (Tm d n)
  | .app f u, acc => peelApps f (u :: acc)
  | head, acc => (head, acc)

/-- Re-apply a list of arguments to a head term. -/
def mkApps {d n : Nat} : Tm d n → List (Tm d n) → Tm d n
  | head, [] => head
  | head, u :: us => mkApps (.app head u) us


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

/-- Defunctionalized dimension substitution: single substitution, the reducts' `DSub.wk1` and
    `DSub.swap01` (issue #125), or a general `DSub` unifier. -/
inductive FastDSub : Nat → Nat → Type where
  | single {d : Nat} (r : Dim d) : FastDSub d (d + 1)
  | wk1 {d : Nat} : FastDSub (d + 2) (d + 1)
  | swap01 {d : Nat} : FastDSub (d + 2) (d + 2)
  | fn {k d : Nat} (σ : DSub k d) : FastDSub k d


def shiftDim {k0 : Nat} (dd : Nat) (r : Dim k0) : Dim (k0 + dd) :=
  match dd with
  | 0 => r
  | dd + 1 => r.dshiftAt 0 (dd + 1) (Nat.le_refl _)


def FastDSub.applyDim {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat)
    (hd : d0 + dd = d) (i : Fin d) : Dim (k0 + dd) :=
  if hlt : i.val < dd then
    .var ⟨i.val, by omega⟩
  else
    match s with
    | .single r =>
        if h0 : i.val = dd then shiftDim dd r
        else .var ⟨i.val - 1, by omega⟩
    | .wk1 =>
        if h0 : i.val = dd then .var ⟨dd, by omega⟩
        else .var ⟨i.val + 1, by omega⟩
    | .swap01 =>
        if h0 : i.val = dd then .var ⟨dd + 1, by omega⟩
        else if h1 : i.val = dd + 1 then .var ⟨dd, by omega⟩
        else .var ⟨i.val, by omega⟩
    | .fn σ =>
        shiftDim dd (σ ⟨i.val - dd, by omega⟩)


def Dim.dsubstFastAt {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Dim d → Dim (k0 + dd)
  | .zero => .zero
  | .one => .one
  | .var i => s.applyDim dd hd i


/-- Dimension substitution on a cofibration under `dd` binders. -/
def Cof.dsubstFastAt {k0 d0 d : Nat}
    (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) : Cof d → Cof (k0 + dd)
  | .ceq r u => .ceq (r.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
  | .cor a b => .cor (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
  | .cand a b => .cand (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
  | .call a => .call (a.dsubstFastAt s (dd + 1) (by omega))


mutual
  /-- Dimension substitution on a type under `dd` dimension binders. -/
  def Ty.dsubstFastAt {k0 d0 d n : Nat}
      (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) : Ty d n → Ty (k0 + dd) n
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B => .sum (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd)
    | .pi A B => .pi (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd)
    | .sigma A B => .sigma (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd)
    | .pathP A a0 a1 =>
        .pathP
          (A.dsubstFastAt s (dd + 1) (by omega))
          (a0.dsubstFastAt s dd hd)
          (a1.dsubstFastAt s dd hd)
    | .u l => .u l
    | .el a => .el (a.dsubstFastAt s dd hd)
    | .glue φ T e B =>
        .glue
          (φ.dsubstFastAt s dd hd)
          (T.dsubstFastAt s dd hd)
          (e.dsubstFastAt s dd hd)
          (B.dsubstFastAt s dd hd)
    | .list A => .list (A.dsubstFastAt s dd hd)
    | .s1 => .s1
    | .trunc A => .trunc (A.dsubstFastAt s dd hd)
    | .id A a0 a1 =>
        .id
          (A.dsubstFastAt s dd hd)
          (a0.dsubstFastAt s dd hd)
          (a1.dsubstFastAt s dd hd)
    | .quot A R => .quot (A.dsubstFastAt s dd hd) (R.dsubstFastAt s dd hd)
    | .pushout A B C f g =>
        .pushout
          (A.dsubstFastAt s dd hd)
          (B.dsubstFastAt s dd hd)
          (C.dsubstFastAt s dd hd)
          (f.dsubstFastAt s dd hd)
          (g.dsubstFastAt s dd hd)

  /-- `Ty.dsubstFastAt` for terms. -/
  def Tm.dsubstFastAt {k0 d0 d n : Nat}
      (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) : Tm d n → Tm (k0 + dd) n
    | .var x => .var x
    | .const c ls => .const c ls
    | .emptyRec C t => .emptyRec (C.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 =>
        .boolRec
          (C.dsubstFastAt s dd hd)
          (t.dsubstFastAt s dd hd)
          (u0.dsubstFastAt s dd hd)
          (u1.dsubstFastAt s dd hd)
    | .zero => .zero
    | .natLit k => .natLit k
    | .succ t => .succ (t.dsubstFastAt s dd hd)
    | .natRec C z sTerm t =>
        .natRec
          (C.dsubstFastAt s dd hd)
          (z.dsubstFastAt s dd hd)
          (sTerm.dsubstFastAt s dd hd)
          (t.dsubstFastAt s dd hd)
    | .inl t => .inl (t.dsubstFastAt s dd hd)
    | .inr t => .inr (t.dsubstFastAt s dd hd)
    | .sumRec C u v t =>
        .sumRec
          (C.dsubstFastAt s dd hd)
          (u.dsubstFastAt s dd hd)
          (v.dsubstFastAt s dd hd)
          (t.dsubstFastAt s dd hd)
    | .lam A t => .lam (A.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .app f u => .app (f.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
    | .pair t u => .pair (t.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
    | .fst t => .fst (t.dsubstFastAt s dd hd)
    | .snd t => .snd (t.dsubstFastAt s dd hd)
    | .plam t => .plam (t.dsubstFastAt s (dd + 1) (by omega))
    | .papp p r => .papp (p.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .abort => .abort
    | .split φ t ψ u =>
        .split
          (φ.dsubstFastAt s dd hd)
          (t.dsubstFastAt s dd hd)
          (ψ.dsubstFastAt s dd hd)
          (u.dsubstFastAt s dd hd)
    | .com A r r' φ t b =>
        .com
          (A.dsubstFastAt s (dd + 1) (by omega))
          (r.dsubstFastAt s dd hd)
          (r'.dsubstFastAt s dd hd)
          (φ.dsubstFastAt s dd hd)
          (t.dsubstFastAt s (dd + 1) (by omega))
          (b.dsubstFastAt s dd hd)
    | .fhcom A r r' φ t b =>
        .fhcom
          (A.dsubstFastAt s dd hd)
          (r.dsubstFastAt s dd hd)
          (r'.dsubstFastAt s dd hd)
          (φ.dsubstFastAt s dd hd)
          (t.dsubstFastAt s (dd + 1) (by omega))
          (b.dsubstFastAt s dd hd)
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
        .cPathP
          (a.dsubstFastAt s (dd + 1) (by omega))
          (a0.dsubstFastAt s dd hd)
          (a1.dsubstFastAt s dd hd)
    | .cGlue φ t e b =>
        .cGlue
          (φ.dsubstFastAt s dd hd)
          (t.dsubstFastAt s dd hd)
          (e.dsubstFastAt s dd hd)
          (b.dsubstFastAt s dd hd)
    | .lift a => .lift (a.dsubstFastAt s dd hd)
    | .glueTm φ T e B t a =>
        .glueTm
          (φ.dsubstFastAt s dd hd)
          (T.dsubstFastAt s dd hd)
          (e.dsubstFastAt s dd hd)
          (B.dsubstFastAt s dd hd)
          (t.dsubstFastAt s dd hd)
          (a.dsubstFastAt s dd hd)
    | .unglue φ e B g =>
        .unglue
          (φ.dsubstFastAt s dd hd)
          (e.dsubstFastAt s dd hd)
          (B.dsubstFastAt s dd hd)
          (g.dsubstFastAt s dd hd)
    | .nil => .nil
    | .cons h t => .cons (h.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .listRec C z c xs =>
        .listRec
          (C.dsubstFastAt s dd hd)
          (z.dsubstFastAt s dd hd)
          (c.dsubstFastAt s dd hd)
          (xs.dsubstFastAt s dd hd)
    | .cList a => .cList (a.dsubstFastAt s dd hd)
    | .base => .base
    | .loop r => .loop (r.dsubstFastAt s dd hd)
    | .s1Rec C b l x =>
        .s1Rec
          (C.dsubstFastAt s dd hd)
          (b.dsubstFastAt s dd hd)
          (l.dsubstFastAt s (dd + 1) (by omega))
          (x.dsubstFastAt s dd hd)
    | .cS1 l => .cS1 l
    | .coeHit A r r' b =>
        .coeHit
          (A.dsubstFastAt s (dd + 1) (by omega))
          (r.dsubstFastAt s dd hd)
          (r'.dsubstFastAt s dd hd)
          (b.dsubstFastAt s dd hd)
    | .inTrunc a => .inTrunc (a.dsubstFastAt s dd hd)
    | .squash x y r =>
        .squash
          (x.dsubstFastAt s dd hd)
          (y.dsubstFastAt s dd hd)
          (r.dsubstFastAt s dd hd)
    | .truncRec C f sq x =>
        .truncRec
          (C.dsubstFastAt s dd hd)
          (f.dsubstFastAt s dd hd)
          (sq.dsubstFastAt s dd hd)
          (x.dsubstFastAt s dd hd)
    | .cTrunc a => .cTrunc (a.dsubstFastAt s dd hd)
    | .idIn φ p => .idIn (φ.dsubstFastAt s dd hd) (p.dsubstFastAt s dd hd)
    | .idRec A a0 C dTerm e =>
        .idRec
          (A.dsubstFastAt s dd hd)
          (a0.dsubstFastAt s dd hd)
          (C.dsubstFastAt s dd hd)
          (dTerm.dsubstFastAt s dd hd)
          (e.dsubstFastAt s dd hd)
    | .cId a a0 a1 =>
        .cId
          (a.dsubstFastAt s dd hd)
          (a0.dsubstFastAt s dd hd)
          (a1.dsubstFastAt s dd hd)
    | .quotIn a => .quotIn (a.dsubstFastAt s dd hd)
    | .quotEq a0 a1 rel r =>
        .quotEq
          (a0.dsubstFastAt s dd hd)
          (a1.dsubstFastAt s dd hd)
          (rel.dsubstFastAt s dd hd)
          (r.dsubstFastAt s dd hd)
    | .quotTrunc x y p q r s' =>
        .quotTrunc
          (x.dsubstFastAt s dd hd)
          (y.dsubstFastAt s dd hd)
          (p.dsubstFastAt s dd hd)
          (q.dsubstFastAt s dd hd)
          (r.dsubstFastAt s dd hd)
          (s'.dsubstFastAt s dd hd)
    | .quotRec C f eq tr x =>
        .quotRec
          (C.dsubstFastAt s dd hd)
          (f.dsubstFastAt s dd hd)
          (eq.dsubstFastAt s dd hd)
          (tr.dsubstFastAt s dd hd)
          (x.dsubstFastAt s dd hd)
    | .cQuot a r => .cQuot (a.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .inlP a => .inlP (a.dsubstFastAt s dd hd)
    | .inrP b => .inrP (b.dsubstFastAt s dd hd)
    | .glueP f g c r =>
        .glueP
          (f.dsubstFastAt s dd hd)
          (g.dsubstFastAt s dd hd)
          (c.dsubstFastAt s dd hd)
          (r.dsubstFastAt s dd hd)
    | .pushoutRec M fl fr fg x =>
        .pushoutRec
          (M.dsubstFastAt s dd hd)
          (fl.dsubstFastAt s dd hd)
          (fr.dsubstFastAt s dd hd)
          (fg.dsubstFastAt s (dd + 1) (by omega))
          (x.dsubstFastAt s dd hd)
    | .cPushout a b c f g =>
        .cPushout
          (a.dsubstFastAt s dd hd)
          (b.dsubstFastAt s dd hd)
          (c.dsubstFastAt s dd hd)
          (f.dsubstFastAt s dd hd)
          (g.dsubstFastAt s dd hd)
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

/-! ## 5. Zero-Closure Shorthands for the HIT & Cubical Reducts (issues #124/#125) -/

/-- Shift a dimension under one fresh dimension binder without a `DSub` closure. -/
abbrev Dim.dshiftFast {d : Nat} (r : Dim d) : Dim (d + 1) :=
  r.dshiftAt 0 1 (Nat.le_refl _)

/-- Shift a cofibration under one fresh dimension binder without `DSub.lift`. -/
abbrev Cof.dshiftFast {d : Nat} (a : Cof d) : Cof (d + 1) :=
  a.dshiftAt 0 1 (Nat.le_refl _)

/-- Substitute `r` for dimension `0` in a cofibration without `DSub.single`/`DSub.lift`. -/
abbrev Cof.dsubst1Fast {d : Nat} (a : Cof (d + 1)) (r : Dim d) : Cof d :=
  a.dsubstFastAt (.single r) 0 rfl

/-- Shift every cofibration of a face context under one fresh dimension binder. -/
def FaceCtx.dshiftFast {d : Nat} : FaceCtx d → FaceCtx (d + 1)
  | [] => []
  | a :: Φ => a.dshiftFast :: FaceCtx.dshiftFast Φ

/-- `A.dsubst DSub.wk1` (insert an unused dimension at index `1`). -/
abbrev Ty.dwk1Fast {d n : Nat} (A : Ty (d + 1) n) : Ty (d + 2) n := A.dsubstFast .wk1
abbrev Tm.dwk1Fast {d n : Nat} (t : Tm (d + 1) n) : Tm (d + 2) n := t.dsubstFast .wk1

/-- `A.dsubst DSub.swap01` (swap the two innermost dimensions). -/
abbrev Ty.dswap01Fast {d n : Nat} (A : Ty (d + 2) n) : Ty (d + 2) n := A.dsubstFast .swap01

/-- Constant-time `Bool` equality on dimensions: endpoints by constructor, variables by index.
    Unlike `decide (r = s)` through the derived `DecidableEq` instance, it builds no boxed
    `Decidable` (`Dim.beq_eq_decide` relates the two). -/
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
