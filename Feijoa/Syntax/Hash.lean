module

public import Feijoa.Syntax.Term

@[expose] public section

/-!
# Counting up to a limit, and hashing (`Feijoa.Syntax.Hash`)

The table of the kernel's comparison (`Feijoa.Kernel.Conv.Stored`) finds a question by its hash. The terms come from
evaluation and share their parts, so that one can be far larger than the memory that it takes (ADR-41). So the table
first counts the nodes of a question up to a limit (`left`), and hashes it only if it stays below. The hash then reads
all of it: a part that it left out could be the only one in which many questions differ.
-/

namespace Feijoa.Syntax

/-! ## Counting -/

/-- How many of `k` nodes are left after the level. -/
def Lvl.left (k : Nat) (l : Lvl) : Nat :=
  if k = 0 then 0 else match l with
  | .zero => k - 1
  | .succ l => l.left (k - 1)
  | .lmax a b => b.left (a.left (k - 1))
  | .lvar _ => k - 1

/-- `Lvl.left` for a list. -/
def Lvl.leftAll (k : Nat) : List Lvl → Nat
  | [] => k
  | l :: ls => if k = 0 then 0 else leftAll (l.left (k - 1)) ls

/-- How many of `k` nodes are left after the face. -/
def Cof.left (k : Nat) {d : Nat} (φ : Cof d) : Nat :=
  if k = 0 then 0 else match φ with
  | .ceq _ _ => k - 3
  | .cor a b => b.left (a.left (k - 1))
  | .cand a b => b.left (a.left (k - 1))
  | .call a => a.left (k - 1)

/-- `Cof.left` for a list. -/
def FaceCtx.left (k : Nat) {d : Nat} : FaceCtx d → Nat
  | [] => k
  | φ :: Φ => if k = 0 then 0 else FaceCtx.left (φ.left (k - 1)) Φ

def TyLeaf.left (k : Nat) : TyLeaf → Nat
  | .u l => l.left (k - 1)
  | _ => k - 1

def TmLeaf.left (k : Nat) : TmLeaf → Nat
  | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => l.left (k - 1)
  | .cU l j => j.left (l.left (k - 1))
  | _ => k - 1

mutual
  /-- How many of `k` nodes are left after the type, with its levels, dimensions and faces. -/
  def Ty.left (k : Nat) {d n : Nat} (t : Ty d n) : Nat :=
    if k = 0 then 0 else match t with
    | .leaf a => a.left k
    | .unOp _ A => A.left (k - 1)
    | .sum A B => B.left (A.left (k - 1))
    | .binder _ A B => B.left (A.left (k - 1))
    | .pathP A a0 a1 => a1.left (a0.left (A.left (k - 1)))
    | .el a => a.left (k - 1)
    | .glue φ T e B => B.left (e.left (T.left (φ.left (k - 1))))
    | .id A a0 a1 => a1.left (a0.left (A.left (k - 1)))
    | .quot A R => R.left (A.left (k - 1))
    | .pushout A B C f g => g.left (f.left (C.left (B.left (A.left (k - 1)))))
  /-- How many of `k` nodes are left after the term, with its levels, dimensions and faces. -/
  def Tm.left (k : Nat) {d n : Nat} (t : Tm d n) : Nat :=
    if k = 0 then 0 else match t with
    | .var _ => k - 1
    | .const _ ls => Lvl.leftAll (k - 1) ls
    | .leaf a => a.left k
    | .unOp _ t => t.left (k - 1)
    | .binOp _ a b => b.left (a.left (k - 1))
    | .cBinder _ a b => b.left (a.left (k - 1))
    | .dim1 _ t _ => t.left (k - 2)
    | .triDim1 _ a b c _ => c.left (b.left (a.left (k - 2)))
    | .coeHit A _ _ b => b.left (A.left (k - 3))
    | .emptyRec C t => t.left (C.left (k - 1))
    | .boolRec C t u0 u1 => u1.left (u0.left (t.left (C.left (k - 1))))
    | .natRec C z s t => t.left (s.left (z.left (C.left (k - 1))))
    | .sumRec C u v t => t.left (v.left (u.left (C.left (k - 1))))
    | .lam A t => t.left (A.left (k - 1))
    | .plam t => t.left (k - 1)
    | .split φ t ψ u => u.left (ψ.left (t.left (φ.left (k - 1))))
    | .com A _ _ φ t b => b.left (t.left (φ.left (A.left (k - 3))))
    | .fhcom A _ _ φ t b => b.left (t.left (φ.left (A.left (k - 3))))
    | .ann t A => A.left (t.left (k - 1))
    | .cPathP a a0 a1 => a1.left (a0.left (a.left (k - 1)))
    | .cGlue φ t e b => b.left (e.left (t.left (φ.left (k - 1))))
    | .glueTm φ T e B t a => a.left (t.left (B.left (e.left (T.left (φ.left (k - 1))))))
    | .unglue φ e B g => g.left (B.left (e.left (φ.left (k - 1))))
    | .listRec C z c xs => xs.left (c.left (z.left (C.left (k - 1))))
    | .loop _ => k - 2
    | .s1Rec C b l x => x.left (l.left (b.left (C.left (k - 1))))
    | .squash x y _ => y.left (x.left (k - 2))
    | .truncRec C f sq x => x.left (sq.left (f.left (C.left (k - 1))))
    | .idIn φ p => p.left (φ.left (k - 1))
    | .idRec A a0 C dTerm e => e.left (dTerm.left (C.left (a0.left (A.left (k - 1)))))
    | .cId a a0 a1 => a1.left (a0.left (a.left (k - 1)))
    | .quotTrunc x y p q _ _ => q.left (p.left (y.left (x.left (k - 3))))
    | .quotRec C f eq tr x => x.left (tr.left (eq.left (f.left (C.left (k - 1)))))
    | .cQuot a r => r.left (a.left (k - 1))
    | .pushoutRec M fl fr fg x => x.left (fg.left (fr.left (fl.left (M.left (k - 1)))))
    | .cPushout a b c f g => g.left (f.left (c.left (b.left (a.left (k - 1)))))
end

/-- How many of `k` nodes are left after the types of the variables. -/
def Ctx.left (k : Nat) {d n : Nat} : Ctx d n → Nat
  | .nil => k
  | .snoc Γ A => if k = 0 then 0 else Γ.left (A.left (k - 1))

/-! ## Hashing -/

/-- Go on with a small number. -/
@[inline] def _root_.UInt64.node (h c : UInt64) : UInt64 := (h ^^^ c) * 0x9E3779B97F4A7C15

/-- Go on with any number. The prime is the largest one below `2 ^ 64`, so that large powers of two differ. -/
@[inline] def _root_.UInt64.nat (h : UInt64) (m : Nat) : UInt64 :=
  h.node (if m < 4294967296 then m.toUInt64 else (m % 18446744073709551557).toUInt64)

/-- Bring the upper digits down, because the tree starts with the last ones. -/
def _root_.UInt64.finish (h : UInt64) : Nat :=
  let h : UInt64 := (h ^^^ (h >>> 32)) * 0xD6E8FEB86659FD93
  (h >>> 16).toNat

def Lvl.hash (h : UInt64) : Lvl → UInt64
  | .zero => h.node 1
  | .succ l => l.hash (h.node 2)
  | .lmax a b => b.hash (a.hash (h.node 3))
  | .lvar i => (h.node 4).nat i

def Lvl.hashAll (h : UInt64) : List Lvl → UInt64
  | [] => h.node 1
  | l :: ls => hashAll (l.hash (h.node 2)) ls

def Dim.hash (h : UInt64) {d : Nat} : Dim d → UInt64
  | .zero => h.node 1
  | .one => h.node 2
  | .var i => (h.node 3).nat i

def Cof.hash (h : UInt64) {d : Nat} : Cof d → UInt64
  | .ceq r s => s.hash (r.hash (h.node 1))
  | .cor a b => b.hash (a.hash (h.node 2))
  | .cand a b => b.hash (a.hash (h.node 3))
  | .call a => a.hash (h.node 4)

def FaceCtx.hash (h : UInt64) {d : Nat} : FaceCtx d → UInt64
  | [] => h.node 1
  | φ :: Φ => FaceCtx.hash (φ.hash (h.node 2)) Φ

def TyLeaf.hash (h : UInt64) : TyLeaf → UInt64
  | .u l => l.hash (h.node 1)
  | a => h.node (64 * a.ctorIdx.toUInt64 + 1)

def TmLeaf.hash (h : UInt64) : TmLeaf → UInt64
  | .natLit m => (h.node 11).nat m
  | .cU l j => j.hash (l.hash (h.node 12))
  | .cEmpty l => l.hash (h.node 13)
  | .cUnit l => l.hash (h.node 14)
  | .cBool l => l.hash (h.node 15)
  | .cNat l => l.hash (h.node 16)
  | .cS1 l => l.hash (h.node 17)
  | a => h.node (64 * a.ctorIdx.toUInt64 + 11)

mutual
  /-- Go on hashing with a type. -/
  def Ty.hash (h : UInt64) {d n : Nat} : Ty d n → UInt64
    | .leaf a => a.hash (h)
    | .unOp op A => A.hash (h.node (64 * op.ctorIdx.toUInt64 + 2))
    | .sum A B => B.hash (A.hash (h.node 3))
    | .binder op A B => B.hash (A.hash (h.node (64 * op.ctorIdx.toUInt64 + 4)))
    | .pathP A a0 a1 => a1.hash (a0.hash (A.hash (h.node 5)))
    | .el a => a.hash (h.node 6)
    | .glue φ T e B => B.hash (e.hash (T.hash (φ.hash (h.node 7))))
    | .id A a0 a1 => a1.hash (a0.hash (A.hash (h.node 8)))
    | .quot A R => R.hash (A.hash (h.node 9))
    | .pushout A B C f g => g.hash (f.hash (C.hash (B.hash (A.hash (h.node 10)))))
  /-- Go on hashing with a term. -/
  def Tm.hash (h : UInt64) {d n : Nat} : Tm d n → UInt64
    | .var x => (h.node 11).nat x
    | .const c ls => Lvl.hashAll ((h.node 12).nat c) ls
    | .leaf a => a.hash (h)
    | .unOp op t => t.hash (h.node (64 * op.ctorIdx.toUInt64 + 14))
    | .binOp op a b => b.hash (a.hash (h.node (64 * op.ctorIdx.toUInt64 + 15)))
    | .cBinder op a b => b.hash (a.hash (h.node (64 * op.ctorIdx.toUInt64 + 16)))
    | .dim1 op t r => r.hash (t.hash (h.node (64 * op.ctorIdx.toUInt64 + 17)))
    | .triDim1 op a b c r => r.hash (c.hash (b.hash (a.hash (h.node (64 * op.ctorIdx.toUInt64 + 18)))))
    | .coeHit A r r' b => b.hash (r'.hash (r.hash (A.hash (h.node 19))))
    | .emptyRec C t => t.hash (C.hash (h.node 20))
    | .boolRec C t u0 u1 => u1.hash (u0.hash (t.hash (C.hash (h.node 21))))
    | .natRec C z s t => t.hash (s.hash (z.hash (C.hash (h.node 22))))
    | .sumRec C u v t => t.hash (v.hash (u.hash (C.hash (h.node 23))))
    | .lam A t => t.hash (A.hash (h.node 24))
    | .plam t => t.hash (h.node 25)
    | .split φ t ψ u => u.hash (ψ.hash (t.hash (φ.hash (h.node 26))))
    | .com A r r' φ t b => b.hash (t.hash (φ.hash (r'.hash (r.hash (A.hash (h.node 27))))))
    | .fhcom A r r' φ t b => b.hash (t.hash (φ.hash (r'.hash (r.hash (A.hash (h.node 28))))))
    | .ann t A => A.hash (t.hash (h.node 29))
    | .cPathP a a0 a1 => a1.hash (a0.hash (a.hash (h.node 30)))
    | .cGlue φ t e b => b.hash (e.hash (t.hash (φ.hash (h.node 31))))
    | .glueTm φ T e B t a => a.hash (t.hash (B.hash (e.hash (T.hash (φ.hash (h.node 32))))))
    | .unglue φ e B g => g.hash (B.hash (e.hash (φ.hash (h.node 33))))
    | .listRec C z c xs => xs.hash (c.hash (z.hash (C.hash (h.node 34))))
    | .loop r => r.hash (h.node 35)
    | .s1Rec C b l x => x.hash (l.hash (b.hash (C.hash (h.node 36))))
    | .squash x y r => r.hash (y.hash (x.hash (h.node 37)))
    | .truncRec C f sq x => x.hash (sq.hash (f.hash (C.hash (h.node 38))))
    | .idIn φ p => p.hash (φ.hash (h.node 39))
    | .idRec A a0 C dTerm e => e.hash (dTerm.hash (C.hash (a0.hash (A.hash (h.node 40)))))
    | .cId a a0 a1 => a1.hash (a0.hash (a.hash (h.node 41)))
    | .quotTrunc x y p q r s => s.hash (r.hash (q.hash (p.hash (y.hash (x.hash (h.node 42))))))
    | .quotRec C f eq tr x => x.hash (tr.hash (eq.hash (f.hash (C.hash (h.node 43)))))
    | .cQuot a r => r.hash (a.hash (h.node 44))
    | .pushoutRec M fl fr fg x => x.hash (fg.hash (fr.hash (fl.hash (M.hash (h.node 45)))))
    | .cPushout a b c f g => g.hash (f.hash (c.hash (b.hash (a.hash (h.node 46)))))
end

/-- Go on hashing with the types of the variables. -/
def Ctx.hash (h : UInt64) {d n : Nat} : Ctx d n → UInt64
  | .nil => h.node 1
  | .snoc Γ A => Γ.hash (A.hash (h.node 2))

end Feijoa.Syntax
