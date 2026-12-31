module

public import Feijoa.Syntax.Term

@[expose] public section

/-!
# A hash that stops at a limit (`Feijoa.Syntax.Hash`)

`Ty.digest` and `Tm.digest` read a type or a term from the left and stop after `Digest.limit` nodes. The table of
the kernel's comparison (`Feijoa.Kernel.Conv.Stored`) finds a question by it. The limit is there because the terms
come from evaluation and share their parts, so that one can be far larger than the memory that it takes (ADR-41).
-/

namespace Feijoa.Syntax

namespace Digest

/-- How many nodes are read. -/
def limit : Nat := 2047

/-- What was read is one number: how many nodes may follow, below 2048, and above that the hash. -/
def start : Nat := limit

/-- Whether everything was read. -/
def full (σ : Nat) : Bool := Nat.beq (σ % 2048) 0

/-- One more node, of the kind `c`. -/
def node (c σ : Nat) : Nat := (σ / 2048 * 1000003 + c + 1) % 2147483647 * 2048 + (σ % 2048 - 1)

end Digest

mutual
  /-- Go on reading with a type. Levels, dimensions and faces are left out. -/
  def Ty.digest (σ : Nat) {d n : Nat} (A : Ty d n) : Nat :=
    if σ % 2048 = 0 then σ else match A with
    | .leaf a => Digest.node (64 * a.ctorIdx + 1) σ
    | .unOp op A => let σ := Digest.node (64 * op.ctorIdx + 2) σ; A.digest σ
    | .sum A B => let σ := Digest.node 3 σ; let σ := A.digest σ; B.digest σ
    | .binder op A B => let σ := Digest.node (64 * op.ctorIdx + 4) σ; let σ := A.digest σ; B.digest σ
    | .pathP A a0 a1 => let σ := Digest.node 5 σ; let σ := A.digest σ; let σ := a0.digest σ; a1.digest σ
    | .el a => let σ := Digest.node 6 σ; a.digest σ
    | .glue _ T e B => let σ := Digest.node 7 σ; let σ := T.digest σ; let σ := e.digest σ; B.digest σ
    | .id A a0 a1 => let σ := Digest.node 8 σ; let σ := A.digest σ; let σ := a0.digest σ; a1.digest σ
    | .quot A R => let σ := Digest.node 9 σ; let σ := A.digest σ; R.digest σ
    | .pushout A B C f g => let σ := Digest.node 10 σ; let σ := A.digest σ; let σ := B.digest σ; let σ := C.digest σ; let σ := f.digest σ; g.digest σ
  /-- Go on reading with a term. -/
  def Tm.digest (σ : Nat) {d n : Nat} (t : Tm d n) : Nat :=
    if σ % 2048 = 0 then σ else match t with
    | .var x => Digest.node (64 * x + 1) σ
    | .const c _ => Digest.node (64 * c + 2) σ
    | .natLit m => Digest.node (64 * m + 3) σ
    | .leaf a => Digest.node (64 * a.ctorIdx + 4) σ
    | .unOp op t => let σ := Digest.node (64 * op.ctorIdx + 5) σ; t.digest σ
    | .binOp op a b => let σ := Digest.node (64 * op.ctorIdx + 6) σ; let σ := a.digest σ; b.digest σ
    | .cBinder op a b => let σ := Digest.node (64 * op.ctorIdx + 7) σ; let σ := a.digest σ; b.digest σ
    | .dim1 op t _ => let σ := Digest.node (64 * op.ctorIdx + 8) σ; t.digest σ
    | .triDim1 op a b c _ => let σ := Digest.node (64 * op.ctorIdx + 9) σ; let σ := a.digest σ; let σ := b.digest σ; c.digest σ
    | .coeHit A _ _ b => let σ := Digest.node 10 σ; let σ := A.digest σ; b.digest σ
    | .emptyRec C t => let σ := Digest.node 11 σ; let σ := C.digest σ; t.digest σ
    | .boolRec C t u0 u1 => let σ := Digest.node 12 σ; let σ := C.digest σ; let σ := t.digest σ; let σ := u0.digest σ; u1.digest σ
    | .natRec C z s t => let σ := Digest.node 13 σ; let σ := C.digest σ; let σ := z.digest σ; let σ := s.digest σ; t.digest σ
    | .sumRec C u v t => let σ := Digest.node 14 σ; let σ := C.digest σ; let σ := u.digest σ; let σ := v.digest σ; t.digest σ
    | .lam A t => let σ := Digest.node 15 σ; let σ := A.digest σ; t.digest σ
    | .plam t => let σ := Digest.node 16 σ; t.digest σ
    | .split _ t _ u => let σ := Digest.node 17 σ; let σ := t.digest σ; u.digest σ
    | .com A _ _ _ t b => let σ := Digest.node 18 σ; let σ := A.digest σ; let σ := t.digest σ; b.digest σ
    | .fhcom A _ _ _ t b => let σ := Digest.node 19 σ; let σ := A.digest σ; let σ := t.digest σ; b.digest σ
    | .ann t A => let σ := Digest.node 20 σ; let σ := t.digest σ; A.digest σ
    | .cPathP a a0 a1 => let σ := Digest.node 21 σ; let σ := a.digest σ; let σ := a0.digest σ; a1.digest σ
    | .cGlue _ t e b => let σ := Digest.node 22 σ; let σ := t.digest σ; let σ := e.digest σ; b.digest σ
    | .glueTm _ T e B t a => let σ := Digest.node 23 σ; let σ := T.digest σ; let σ := e.digest σ; let σ := B.digest σ; let σ := t.digest σ; a.digest σ
    | .unglue _ e B g => let σ := Digest.node 24 σ; let σ := e.digest σ; let σ := B.digest σ; g.digest σ
    | .listRec C z c xs => let σ := Digest.node 25 σ; let σ := C.digest σ; let σ := z.digest σ; let σ := c.digest σ; xs.digest σ
    | .loop _ => Digest.node 26 σ
    | .s1Rec C b l x => let σ := Digest.node 27 σ; let σ := C.digest σ; let σ := b.digest σ; let σ := l.digest σ; x.digest σ
    | .squash x y _ => let σ := Digest.node 28 σ; let σ := x.digest σ; y.digest σ
    | .truncRec C f sq x => let σ := Digest.node 29 σ; let σ := C.digest σ; let σ := f.digest σ; let σ := sq.digest σ; x.digest σ
    | .idIn _ p => let σ := Digest.node 30 σ; p.digest σ
    | .idRec A a0 C dTerm e => let σ := Digest.node 31 σ; let σ := A.digest σ; let σ := a0.digest σ; let σ := C.digest σ; let σ := dTerm.digest σ; e.digest σ
    | .cId a a0 a1 => let σ := Digest.node 32 σ; let σ := a.digest σ; let σ := a0.digest σ; a1.digest σ
    | .quotTrunc x y p q _ _ => let σ := Digest.node 33 σ; let σ := x.digest σ; let σ := y.digest σ; let σ := p.digest σ; q.digest σ
    | .quotRec C f eq tr x => let σ := Digest.node 34 σ; let σ := C.digest σ; let σ := f.digest σ; let σ := eq.digest σ; let σ := tr.digest σ; x.digest σ
    | .cQuot a r => let σ := Digest.node 35 σ; let σ := a.digest σ; r.digest σ
    | .pushoutRec M fl fr fg x => let σ := Digest.node 36 σ; let σ := M.digest σ; let σ := fl.digest σ; let σ := fr.digest σ; let σ := fg.digest σ; x.digest σ
    | .cPushout a b c f g => let σ := Digest.node 37 σ; let σ := a.digest σ; let σ := b.digest σ; let σ := c.digest σ; let σ := f.digest σ; g.digest σ
end

/-- Go on reading with the types of the variables, but at most 16 nodes of each. -/
def Ctx.digestHeads (σ : Nat) {d n : Nat} : Ctx d n → Nat
  | .nil => σ
  | .snoc Γ A => Γ.digestHeads (A.digest (σ / 2048 * 2048 + 16))

/-- Go on reading with the types of the variables, the last one first. -/
def Ctx.digest (σ : Nat) {d n : Nat} : Ctx d n → Nat
  | .nil => σ
  | .snoc Γ A => if σ % 2048 = 0 then σ else Γ.digest (A.digest (Digest.node 1 σ))

end Feijoa.Syntax
