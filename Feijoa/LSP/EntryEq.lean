import Feijoa.Frontend.ObjectFile.Interface

/-!
# Two Interface Entries That Compare Equal Are Equal (`Feijoa.LSP.EntryEq`)

`sameGlobal` compares what importers see of a declaration (`GlobalInfo`), down to the types and
bodies, which are elaborator terms (`ETm`). `sameGlobal_eq` proves that entries which compare equal
are equal. The server's store of elaborated imports (`Feijoa.LSP.ElabMemo`) rests on it.

The file is separate so that edits to the server don't repeat the proof over the constructors of
`ETm`.
-/

namespace Feijoa.LSP

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.Frontend.ObjectFile

/-- `eq_of_beq` at `Nat` would bring in `Classical.choice`. -/
theorem nat_eq_of_beq {a b : Nat} (h : (a == b) = true) : a = b :=
  Nat.eq_of_beq_eq_true h

theorem ELeaf.beq_eq {a b : ELeaf} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | exact Bool.noConfusion h
    | exact congrArg _ (eq_of_beq (α := ELvl) h)
    | exact congrArg _ (nat_eq_of_beq h)
    | (obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
       first
         | exact congr (congrArg ELeaf.cU (eq_of_beq (α := ELvl) h1)) (eq_of_beq (α := ELvl) h2)
         | (obtain ⟨h2, h3⟩ := Bool.and_eq_true _ _ |>.mp h2
            rw [eq_of_beq (α := Option ModName) h1, eq_of_beq (α := Name) h2,
              eq_of_beq (α := List ELvl) h3]))

set_option maxHeartbeats 600000 in
mutual
  theorem ETm.beqList_eq : ∀ (xs ys : List ETm), ETm.beqList xs ys = true → xs = ys
    | [], ys, h => by
        cases ys with
        | nil => rfl
        | cons _ _ => exact Bool.noConfusion h
    | x :: xs, ys, h => by
        cases ys with
        | nil => exact Bool.noConfusion h
        | cons y ys =>
            have h' : (x.beq y && ETm.beqList xs ys) = true := h
            obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h'
            rw [ETm.beq_eq x y h1, ETm.beqList_eq xs ys h2]

  theorem ETm.beq_eq : ∀ (t1 t2 : ETm), ETm.beq t1 t2 = true → t1 = t2
    | .leaf a, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i b
        have h' : (a == b) = true := h
        rw [ELeaf.beq_eq h']
    | .unOp o1 a, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i o2 b
        have h' : (o1 == o2 && a.beq b) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨h1, h2⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq a b h2]
    | .binOp o1 a1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i o2 a2 b2
        have h' : (o1 == o2 && a1.beq a2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨h1, h2⟩, h3⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq a1 a2 h2, ETm.beq_eq b1 b2 h3]
    | .lvar i, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i j
        have h' : (i == j) = true := h
        rw [nat_eq_of_beq h']
    | .loop r, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i s
        have h' : (r == s) = true := h
        rw [eq_of_beq h']
    | .merid a1 r1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i a2 r2
        have h' : (r1 == r2 && a1.beq a2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨h1, h2⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq a1 a2 h2]
    | .squash x1 y1 r1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 y2 r2
        have h' : (r1 == r2 && x1.beq x2 && y1.beq y2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨h1, h2⟩, h3⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq x1 x2 h2, ETm.beq_eq y1 y2 h3]
    | .pi m1 x1 A1 B1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i m2 x2 A2 B2
        have h' : (m1 == m2 && x1 == x2 && A1.beq A2 && B1.beq B2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, ETm.beq_eq A1 A2 h3, ETm.beq_eq B1 B2 h4]
    | .sigma x1 A1 B1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 A2 B2
        have h' : (x1 == x2 && A1.beq A2 && B1.beq B2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨h1, h2⟩, h3⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq A1 A2 h2, ETm.beq_eq B1 B2 h3]
    | .pathP i1 A1 x1 y1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i i2 A2 x2 y2
        have h' : (i1 == i2 && A1.beq A2 && x1.beq x2 && y1.beq y2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq A1 A2 h2, ETm.beq_eq x1 x2 h3, ETm.beq_eq y1 y2 h4]
    | .cPi x1 a1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 a2 b2
        have h' : (x1 == x2 && a1.beq a2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨h1, h2⟩, h3⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq a1 a2 h2, ETm.beq_eq b1 b2 h3]
    | .cSigma x1 a1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 a2 b2
        have h' : (x1 == x2 && a1.beq a2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨h1, h2⟩, h3⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq a1 a2 h2, ETm.beq_eq b1 b2 h3]
    | .cPathP i1 a1 x1 y1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i i2 a2 x2 y2
        have h' : (i1 == i2 && a1.beq a2 && x1.beq x2 && y1.beq y2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq a1 a2 h2, ETm.beq_eq x1 x2 h3, ETm.beq_eq y1 y2 h4]
    | .id A1 x1 y1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i A2 x2 y2
        have h' : (A1.beq A2 && x1.beq x2 && y1.beq y2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨h1, h2⟩, h3⟩ := h'
        rw [ETm.beq_eq A1 A2 h1, ETm.beq_eq x1 x2 h2, ETm.beq_eq y1 y2 h3]
    | .cId a1 x1 y1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i a2 x2 y2
        have h' : (a1.beq a2 && x1.beq x2 && y1.beq y2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨h1, h2⟩, h3⟩ := h'
        rw [ETm.beq_eq a1 a2 h1, ETm.beq_eq x1 x2 h2, ETm.beq_eq y1 y2 h3]
    | .idIn φ1 p1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i φ2 p2
        have h' : (φ1 == φ2 && p1.beq p2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨h1, h2⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq p1 p2 h2]
    | .quot A1 x1 y1 R1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i A2 x2 y2 R2
        have h' : (x1 == x2 && y1 == y2 && A1.beq A2 && R1.beq R2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, ETm.beq_eq A1 A2 h3, ETm.beq_eq R1 R2 h4]
    | .cQuot a1 x1 y1 r1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i a2 x2 y2 r2
        have h' : (x1 == x2 && y1 == y2 && a1.beq a2 && r1.beq r2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, ETm.beq_eq a1 a2 h3, ETm.beq_eq r1 r2 h4]
    | .quotEq a01 a11 rel1 r1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i a02 a12 rel2 r2
        have h' : (r1 == r2 && a01.beq a02 && a11.beq a12 && rel1.beq rel2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq a01 a02 h2, ETm.beq_eq a11 a12 h3, ETm.beq_eq rel1 rel2 h4]
    | .quotTrunc x1 y1 p1 q1 r1 s1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 y2 p2 q2 r2 s2
        have h' : (r1 == r2 && s1 == s2 && x1.beq x2 && y1.beq y2 && p1.beq p2 && q1.beq q2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, ETm.beq_eq x1 x2 h3, ETm.beq_eq y1 y2 h4,
          ETm.beq_eq p1 p2 h5, ETm.beq_eq q1 q2 h6]
    | .pushout A1 B1 C1 f1 g1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i A2 B2 C2 f2 g2
        have h' : (A1.beq A2 && B1.beq B2 && C1.beq C2 && f1.beq f2 && g1.beq g2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
        rw [ETm.beq_eq A1 A2 h1, ETm.beq_eq B1 B2 h2, ETm.beq_eq C1 C2 h3, ETm.beq_eq f1 f2 h4,
          ETm.beq_eq g1 g2 h5]
    | .cPushout a1 b1 c1 f1 g1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i a2 b2 c2 f2 g2
        have h' : (a1.beq a2 && b1.beq b2 && c1.beq c2 && f1.beq f2 && g1.beq g2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
        rw [ETm.beq_eq a1 a2 h1, ETm.beq_eq b1 b2 h2, ETm.beq_eq c1 c2 h3, ETm.beq_eq f1 f2 h4,
          ETm.beq_eq g1 g2 h5]
    | .glueP f1 g1 c1 r1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i f2 g2 c2 r2
        have h' : (r1 == r2 && f1.beq f2 && g1.beq g2 && c1.beq c2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq f1 f2 h2, ETm.beq_eq g1 g2 h3, ETm.beq_eq c1 c2 h4]
    | .lam x1 A1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 A2 b2
        have h' : (x1 == x2 && A1.beq A2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨h1, h2⟩, h3⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq A1 A2 h2, ETm.beq_eq b1 b2 h3]
    | .plam i1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i i2 b2
        have h' : (i1 == i2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨h1, h2⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq b1 b2 h2]
    | .papp p1 r1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i p2 r2
        have h' : (r1 == r2 && p1.beq p2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨h1, h2⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq p1 p2 h2]
    | .split φ1 t1 ψ1 u1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i φ2 t2 ψ2 u2
        have h' : (φ1 == φ2 && ψ1 == ψ2 && t1.beq t2 && u1.beq u2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, ETm.beq_eq t1 t2 h3, ETm.beq_eq u1 u2 h4]
    | .glue φ1 T1 e1 B1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i φ2 T2 e2 B2
        have h' : (φ1 == φ2 && T1.beq T2 && e1.beq e2 && B1.beq B2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq T1 T2 h2, ETm.beq_eq e1 e2 h3, ETm.beq_eq B1 B2 h4]
    | .cGlue φ1 t1 e1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i φ2 t2 e2 b2
        have h' : (φ1 == φ2 && t1.beq t2 && e1.beq e2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq t1 t2 h2, ETm.beq_eq e1 e2 h3, ETm.beq_eq b1 b2 h4]
    | .glueTm φ1 T1 e1 t1 B1 a1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i φ2 T2 e2 t2 B2 a2
        have h' : (φ1 == φ2 && T1.beq T2 && e1.beq e2 && t1.beq t2 && B1.beq B2 && a1.beq a2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq T1 T2 h2, ETm.beq_eq e1 e2 h3, ETm.beq_eq t1 t2 h4,
          ETm.beq_eq B1 B2 h5, ETm.beq_eq a1 a2 h6]
    | .unglue φ1 e1 B1 g1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i φ2 e2 B2 g2
        have h' : (φ1 == φ2 && e1.beq e2 && B1.beq B2 && g1.beq g2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq e1 e2 h2, ETm.beq_eq B1 B2 h3, ETm.beq_eq g1 g2 h4]
    | .com i1 A1 r1 s1 φ1 j1 t1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i i2 A2 r2 s2 φ2 j2 t2 b2
        have h' : (i1 == i2 && r1 == r2 && s1 == s2 && φ1 == φ2 && j1 == j2 && A1.beq A2 && t1.beq t2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, eq_of_beq h4, eq_of_beq h5,
          ETm.beq_eq A1 A2 h6, ETm.beq_eq t1 t2 h7, ETm.beq_eq b1 b2 h8]
    | .fhcom A1 r1 s1 φ1 j1 t1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i A2 r2 s2 φ2 j2 t2 b2
        have h' : (r1 == r2 && s1 == s2 && φ1 == φ2 && j1 == j2 && A1.beq A2 && t1.beq t2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, eq_of_beq h4, ETm.beq_eq A1 A2 h5,
          ETm.beq_eq t1 t2 h6, ETm.beq_eq b1 b2 h7]
    | .coe i1 A1 r1 s1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i i2 A2 r2 s2 b2
        have h' : (i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, ETm.beq_eq A1 A2 h4, ETm.beq_eq b1 b2 h5]
    | .coeSusp i1 A1 r1 s1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i i2 A2 r2 s2 b2
        have h' : (i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, ETm.beq_eq A1 A2 h4, ETm.beq_eq b1 b2 h5]
    | .coeTrunc i1 A1 r1 s1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i i2 A2 r2 s2 b2
        have h' : (i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, ETm.beq_eq A1 A2 h4, ETm.beq_eq b1 b2 h5]
    | .coeId i1 A1 x1 y1 r1 s1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i i2 A2 x2 y2 r2 s2 b2
        have h' : (i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && x1.beq x2 && y1.beq y2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, ETm.beq_eq A1 A2 h4, ETm.beq_eq x1 x2 h5,
          ETm.beq_eq y1 y2 h6, ETm.beq_eq b1 b2 h7]
    | .coeQuot i1 A1 x1 y1 R1 r1 s1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i i2 A2 x2 y2 R2 r2 s2 b2
        have h' : (i1 == i2 && x1 == x2 && y1 == y2 && r1 == r2 && s1 == s2 && A1.beq A2 && R1.beq R2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, eq_of_beq h4, eq_of_beq h5,
          ETm.beq_eq A1 A2 h6, ETm.beq_eq R1 R2 h7, ETm.beq_eq b1 b2 h8]
    | .coePushout i1 A1 B1 C1 f1 g1 r1 s1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i i2 A2 B2 C2 f2 g2 r2 s2 b2
        have h' : (i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && B1.beq B2 && C1.beq C2 && f1.beq f2 && g1.beq g2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, ETm.beq_eq A1 A2 h4, ETm.beq_eq B1 B2 h5,
          ETm.beq_eq C1 C2 h6, ETm.beq_eq f1 f2 h7, ETm.beq_eq g1 g2 h8, ETm.beq_eq b1 b2 h9]
    | .hcom A1 r1 s1 φ1 j1 t1 b1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i A2 r2 s2 φ2 j2 t2 b2
        have h' : (r1 == r2 && s1 == s2 && φ1 == φ2 && j1 == j2 && A1.beq A2 && t1.beq t2 && b1.beq b2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, eq_of_beq h4, ETm.beq_eq A1 A2 h5,
          ETm.beq_eq t1 t2 h6, ETm.beq_eq b1 b2 h7]
    | .emptyRec x1 C1 t1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 C2 t2
        have h' : (x1 == x2 && C1.beq C2 && t1.beq t2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨h1, h2⟩, h3⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq C1 C2 h2, ETm.beq_eq t1 t2 h3]
    | .boolRec x1 C1 t1 u1 v1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 C2 t2 u2 v2
        have h' : (x1 == x2 && C1.beq C2 && t1.beq t2 && u1.beq u2 && v1.beq v2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
        rw [eq_of_beq h1, ETm.beq_eq C1 C2 h2, ETm.beq_eq t1 t2 h3, ETm.beq_eq u1 u2 h4,
          ETm.beq_eq v1 v2 h5]
    | .natRec x1 C1 z1 k1 r1 s1 t1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 C2 z2 k2 r2 s2 t2
        have h' : (x1 == x2 && k1 == k2 && r1 == r2 && C1.beq C2 && z1.beq z2 && s1.beq s2 && t1.beq t2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, ETm.beq_eq C1 C2 h4, ETm.beq_eq z1 z2 h5,
          ETm.beq_eq s1 s2 h6, ETm.beq_eq t1 t2 h7]
    | .sumRec x1 C1 a1 u1 b1 v1 t1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 C2 a2 u2 b2 v2 t2
        have h' : (x1 == x2 && a1 == a2 && b1 == b2 && C1.beq C2 && u1.beq u2 && v1.beq v2 && t1.beq t2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, ETm.beq_eq C1 C2 h4, ETm.beq_eq u1 u2 h5,
          ETm.beq_eq v1 v2 h6, ETm.beq_eq t1 t2 h7]
    | .listRec x1 C1 z1 h1 t1 r1 c1 xs1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 C2 z2 h2 t2 r2 c2 xs2
        have h' : (x1 == x2 && h1 == h2 && t1 == t2 && r1 == r2 && C1.beq C2 && z1.beq z2 && c1.beq c2 && xs1.beq xs2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, eq_of_beq h4, ETm.beq_eq C1 C2 h5,
          ETm.beq_eq z1 z2 h6, ETm.beq_eq c1 c2 h7, ETm.beq_eq xs1 xs2 h8]
    | .s1Rec x1 C1 b1 i1 l1 sc1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 C2 b2 i2 l2 sc2
        have h' : (x1 == x2 && i1 == i2 && C1.beq C2 && b1.beq b2 && l1.beq l2 && sc1.beq sc2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, ETm.beq_eq C1 C2 h3, ETm.beq_eq b1 b2 h4,
          ETm.beq_eq l1 l2 h5, ETm.beq_eq sc1 sc2 h6]
    | .suspRec x1 C1 n1 s1 a1 i1 m1 sc1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 C2 n2 s2 a2 i2 m2 sc2
        have h' : (x1 == x2 && a1 == a2 && i1 == i2 && C1.beq C2 && n1.beq n2 && s1.beq s2 && m1.beq m2 && sc1.beq sc2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, ETm.beq_eq C1 C2 h4, ETm.beq_eq n1 n2 h5,
          ETm.beq_eq s1 s2 h6, ETm.beq_eq m1 m2 h7, ETm.beq_eq sc1 sc2 h8]
    | .truncRec x1 C1 a1 f1 sq1 sc1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 C2 a2 f2 sq2 sc2
        have h' : (x1 == x2 && a1 == a2 && C1.beq C2 && f1.beq f2 && sq1.beq sq2 && sc1.beq sc2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, ETm.beq_eq C1 C2 h3, ETm.beq_eq f1 f2 h4,
          ETm.beq_eq sq1 sq2 h5, ETm.beq_eq sc1 sc2 h6]
    | .idRec y1 p1 C1 A1 a01 d1 e1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i y2 p2 C2 A2 a02 d2 e2
        have h' : (y1 == y2 && p1 == p2 && C1.beq C2 && A1.beq A2 && a01.beq a02 && d1.beq d2 && e1.beq e2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, ETm.beq_eq C1 C2 h3, ETm.beq_eq A1 A2 h4,
          ETm.beq_eq a01 a02 h5, ETm.beq_eq d1 d2 h6, ETm.beq_eq e1 e2 h7]
    | .quotRec x1 C1 a1 f1 eq1 tr1 sc1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 C2 a2 f2 eq2 tr2 sc2
        have h' : (x1 == x2 && a1 == a2 && C1.beq C2 && f1.beq f2 && eq1.beq eq2 && tr1.beq tr2 && sc1.beq sc2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, ETm.beq_eq C1 C2 h3, ETm.beq_eq f1 f2 h4,
          ETm.beq_eq eq1 eq2 h5, ETm.beq_eq tr1 tr2 h6, ETm.beq_eq sc1 sc2 h7]
    | .pushoutRec x1 M1 a1 fl1 b1 fr1 c1 i1 fg1 sc1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2 M2 a2 fl2 b2 fr2 c2 i2 fg2 sc2
        have h' : (x1 == x2 && a1 == a2 && b1 == b2 && c1 == c2 && i1 == i2 && M1.beq M2 && fl1.beq fl2 && fr1.beq fr2 && fg1.beq fg2 && sc1.beq sc2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h'
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, eq_of_beq h4, eq_of_beq h5,
          ETm.beq_eq M1 M2 h6, ETm.beq_eq fl1 fl2 h7, ETm.beq_eq fr1 fr2 h8,
          ETm.beq_eq fg1 fg2 h9, ETm.beq_eq sc1 sc2 h10]
    | .emeta id1 ds1 ts1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i id2 ds2 ts2
        have h' : (id1 == id2 && ds1 == ds2 && ETm.beqList ts1 ts2) = true := h
        simp only [Bool.and_eq_true] at h'
        obtain ⟨⟨h1, h2⟩, h3⟩ := h'
        rw [nat_eq_of_beq h1, eq_of_beq h2, ETm.beqList_eq ts1 ts2 h3]
end

theorem ETm.optBeq_eq : ∀ {a b : Option ETm}, (a == b) = true → a = b
  | none, none, _ => rfl
  | none, some _, h | some _, none, h => Bool.noConfusion h
  | some a, some b, h => congrArg some (ETm.beq_eq a b h)

theorem sameGlobal_eq {a b : GlobalInfo} (h : sameGlobal a b = true) : a = b := by
  cases a with | mk m1 n1 l1 t1 bm1 b1 s1 i1 =>
  cases b with | mk m2 n2 l2 t2 bm2 b2 s2 i2 =>
  simp only [sameGlobal, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hn⟩, hl⟩, ht⟩, hbm⟩, hb⟩, hs⟩, hi⟩ := h
  rw [eq_of_beq hm, eq_of_beq hn, eq_of_beq hl, ETm.beq_eq t1 t2 ht, eq_of_beq hbm,
    ETm.optBeq_eq hb, eq_of_beq hs, eq_of_beq hi]

end Feijoa.LSP
