import Feijoa.Frontend.Surface.ElabIR.Types

/-!
# Surface Elaboration IR Traversals (`Feijoa.Frontend.Surface.ElabIR.Ops`)

Shifting, substitution, spine instantiation, variable counting/abstraction, metavariable
occurs checks, level substitution, and helper constructors on `ETm`.
All `ETm` traversals use explicit structural recursion (`termination_by structural`) and
1-line-per-constructor arms to avoid well-founded `sizeOf` proofs and 52-argument match splitters.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend

/-! ## 4. Compact Receiver-First Traversals on `ETm` -/

mutual
  def ETm.tshiftList (es : List ETm) (c : Nat) (k : Nat := 1) : List ETm :=
    match es with
    | [] => []
    | x :: xs => x.tshift c k :: ETm.tshiftList xs c k
  termination_by structural es

  def ETm.tshift (t : ETm) (c : Nat) (k : Nat := 1) : ETm :=
    match t with
    | .leaf l => .leaf l
    | .unOp op a => .unOp op (a.tshift c k)
    | .binOp op a b => .binOp op (a.tshift c k) (b.tshift c k)
    | .lvar idx => .lvar (if idx >= c then idx + k else idx)
    | .loop r => .loop r
    | .squash x y r => .squash (x.tshift c k) (y.tshift c k) r
    | .pi m x A B => .pi m x (A.tshift c k) (B.tshift (c + 1) k)
    | .sigma x A B => .sigma x (A.tshift c k) (B.tshift (c + 1) k)
    | .pathP i A a0 a1 => .pathP i (A.tshift c k) (a0.tshift c k) (a1.tshift c k)
    | .cPi x a b => .cPi x (a.tshift c k) (b.tshift (c + 1) k)
    | .cSigma x a b => .cSigma x (a.tshift c k) (b.tshift (c + 1) k)
    | .cPathP i a a0 a1 => .cPathP i (a.tshift c k) (a0.tshift c k) (a1.tshift c k)
    | .id A a0 a1 => .id (A.tshift c k) (a0.tshift c k) (a1.tshift c k)
    | .cId a a0 a1 => .cId (a.tshift c k) (a0.tshift c k) (a1.tshift c k)
    | .idIn φ p => .idIn φ (p.tshift c k)
    | .quot A x y R => .quot (A.tshift c k) x y (R.tshift (c + 2) k)
    | .cQuot a x y r => .cQuot (a.tshift c k) x y (r.tshift (c + 2) k)
    | .quotEq a0 a1 rel r => .quotEq (a0.tshift c k) (a1.tshift c k) (rel.tshift c k) r
    | .quotTrunc x y p q r s => .quotTrunc (x.tshift c k) (y.tshift c k) (p.tshift c k) (q.tshift c k) r s
    | .pushout A B C f g =>
        .pushout (A.tshift c k) (B.tshift c k) (C.tshift c k) (f.tshift c k) (g.tshift c k)
    | .cPushout a b cp f g =>
        .cPushout (a.tshift c k) (b.tshift c k) (cp.tshift c k) (f.tshift c k) (g.tshift c k)
    | .glueP f g cp r => .glueP (f.tshift c k) (g.tshift c k) (cp.tshift c k) r
    | .lam x A b => .lam x (A.tshift c k) (b.tshift (c + 1) k)
    | .plam i b => .plam i (b.tshift c k)
    | .papp p r => .papp (p.tshift c k) r
    | .split φ a ψ b => .split φ (a.tshift c k) ψ (b.tshift c k)
    | .glue φ T e B => .glue φ (T.tshift c k) (e.tshift c k) (B.tshift c k)
    | .cGlue φ a e b => .cGlue φ (a.tshift c k) (e.tshift c k) (b.tshift c k)
    | .glueTm φ T e u B a => .glueTm φ (T.tshift c k) (e.tshift c k) (u.tshift c k) (B.tshift c k) (a.tshift c k)
    | .unglue φ e B g => .unglue φ (e.tshift c k) (B.tshift c k) (g.tshift c k)
    | .com i A r r' φ j u b => .com i (A.tshift c k) r r' φ j (u.tshift c k) (b.tshift c k)
    | .fhcom A r r' φ j u b => .fhcom (A.tshift c k) r r' φ j (u.tshift c k) (b.tshift c k)
    | .coe i A r r' b => .coe i (A.tshift c k) r r' (b.tshift c k)
    | .coeTrunc i A r r' b => .coeTrunc i (A.tshift c k) r r' (b.tshift c k)
    | .coeId i A a0 a1 r r' b =>
        .coeId i (A.tshift c k) (a0.tshift c k) (a1.tshift c k) r r' (b.tshift c k)
    | .coeQuot i A x y R r r' b =>
        .coeQuot i (A.tshift c k) x y (R.tshift (c + 2) k) r r' (b.tshift c k)
    | .coePushout i A B C f g r r' b =>
        .coePushout i (A.tshift c k) (B.tshift c k) (C.tshift c k)
          (f.tshift c k) (g.tshift c k) r r' (b.tshift c k)
    | .hcom A r r' φ j u b => .hcom (A.tshift c k) r r' φ j (u.tshift c k) (b.tshift c k)
    | .emptyRec x C u => .emptyRec x (C.tshift (c + 1) k) (u.tshift c k)
    | .boolRec x C u u0 u1 => .boolRec x (C.tshift (c + 1) k) (u.tshift c k) (u0.tshift c k) (u1.tshift c k)
    | .natRec x C z k' r s u => .natRec x (C.tshift (c + 1) k) (z.tshift c k) k' r (s.tshift (c + 2) k) (u.tshift c k)
    | .sumRec x C a u0 b v u =>
        .sumRec x (C.tshift (c + 1) k) a (u0.tshift (c + 1) k) b (v.tshift (c + 1) k) (u.tshift c k)
    | .listRec x C z h t' r col xs =>
        .listRec x (C.tshift (c + 1) k) (z.tshift c k) h t' r (col.tshift (c + 3) k) (xs.tshift c k)
    | .s1Rec x C b i l sc => .s1Rec x (C.tshift (c + 1) k) (b.tshift c k) i (l.tshift c k) (sc.tshift c k)
    | .truncRec x C a f sq sc =>
        .truncRec x (C.tshift (c + 1) k) a (f.tshift (c + 1) k) (sq.tshift c k) (sc.tshift c k)
    | .idRec y p C A a0 d e =>
        .idRec y p (C.tshift (c + 2) k) (A.tshift c k) (a0.tshift c k) (d.tshift c k) (e.tshift c k)
    | .quotRec x C a f eq tr sc =>
        .quotRec x (C.tshift (c + 1) k) a (f.tshift (c + 1) k) (eq.tshift c k) (tr.tshift c k) (sc.tshift c k)
    | .pushoutRec x M a fl b fr cp i fg sc =>
        .pushoutRec x (M.tshift (c + 1) k) a (fl.tshift (c + 1) k) b (fr.tshift (c + 1) k)
          cp i (fg.tshift (c + 1) k) (sc.tshift c k)
    | .emeta mid ds ts => .emeta mid ds (ETm.tshiftList ts c k)

  termination_by structural t
end

mutual
  def ETm.dshiftList (es : List ETm) (c : Nat) (k : Nat := 1) : List ETm :=
    match es with
    | [] => []
    | x :: xs => x.dshift c k :: ETm.dshiftList xs c k
  termination_by structural es

  def ETm.dshift (t : ETm) (c : Nat) (k : Nat := 1) : ETm :=
    match t with
    | .leaf l => .leaf l
    | .unOp op a => .unOp op (a.dshift c k)
    | .binOp op a b => .binOp op (a.dshift c k) (b.dshift c k)
    | .lvar idx => .lvar idx
    | .loop r => .loop (r.shift c k)
    | .squash x y r => .squash (x.dshift c k) (y.dshift c k) (r.shift c k)
    | .pi m x A B => .pi m x (A.dshift c k) (B.dshift c k)
    | .sigma x A B => .sigma x (A.dshift c k) (B.dshift c k)
    | .pathP i A a0 a1 => .pathP i (A.dshift (c + 1) k) (a0.dshift c k) (a1.dshift c k)
    | .cPi x a b => .cPi x (a.dshift c k) (b.dshift c k)
    | .cSigma x a b => .cSigma x (a.dshift c k) (b.dshift c k)
    | .cPathP i a a0 a1 => .cPathP i (a.dshift (c + 1) k) (a0.dshift c k) (a1.dshift c k)
    | .id A a0 a1 => .id (A.dshift c k) (a0.dshift c k) (a1.dshift c k)
    | .cId a a0 a1 => .cId (a.dshift c k) (a0.dshift c k) (a1.dshift c k)
    | .idIn φ p => .idIn (φ.dshift c k) (p.dshift c k)
    | .quot A x y R => .quot (A.dshift c k) x y (R.dshift c k)
    | .cQuot a x y r => .cQuot (a.dshift c k) x y (r.dshift c k)
    | .quotEq a0 a1 rel r => .quotEq (a0.dshift c k) (a1.dshift c k) (rel.dshift c k) (r.shift c k)
    | .quotTrunc x y p q r s =>
        .quotTrunc (x.dshift c k) (y.dshift c k) (p.dshift c k) (q.dshift c k) (r.shift c k) (s.shift c k)
    | .pushout A B C f g =>
        .pushout (A.dshift c k) (B.dshift c k) (C.dshift c k) (f.dshift c k) (g.dshift c k)
    | .cPushout a b cp f g =>
        .cPushout (a.dshift c k) (b.dshift c k) (cp.dshift c k) (f.dshift c k) (g.dshift c k)
    | .glueP f g cp r => .glueP (f.dshift c k) (g.dshift c k) (cp.dshift c k) (r.shift c k)
    | .lam x A b => .lam x (A.dshift c k) (b.dshift c k)
    | .plam i b => .plam i (b.dshift (c + 1) k)
    | .papp p r => .papp (p.dshift c k) (r.shift c k)
    | .split φ a ψ b => .split (φ.dshift c k) (a.dshift c k) (ψ.dshift c k) (b.dshift c k)
    | .glue φ T e B => .glue (φ.dshift c k) (T.dshift c k) (e.dshift c k) (B.dshift c k)
    | .cGlue φ a e b => .cGlue (φ.dshift c k) (a.dshift c k) (e.dshift c k) (b.dshift c k)
    | .glueTm φ T e u B a =>
        .glueTm (φ.dshift c k) (T.dshift c k) (e.dshift c k) (u.dshift c k) (B.dshift c k) (a.dshift c k)
    | .unglue φ e B g => .unglue (φ.dshift c k) (e.dshift c k) (B.dshift c k) (g.dshift c k)
    | .com i A r r' φ j u b =>
        .com i (A.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (φ.dshift c k) j (u.dshift (c + 1) k) (b.dshift c k)
    | .fhcom A r r' φ j u b =>
        .fhcom (A.dshift c k) (r.shift c k) (r'.shift c k) (φ.dshift c k) j (u.dshift (c + 1) k) (b.dshift c k)
    | .coe i A r r' b => .coe i (A.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (b.dshift c k)
    | .coeTrunc i A r r' b => .coeTrunc i (A.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (b.dshift c k)
    | .coeId i A a0 a1 r r' b =>
        .coeId i (A.dshift (c + 1) k) (a0.dshift (c + 1) k) (a1.dshift (c + 1) k)
          (r.shift c k) (r'.shift c k) (b.dshift c k)
    | .coeQuot i A x y R r r' b =>
        .coeQuot i (A.dshift (c + 1) k) x y (R.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (b.dshift c k)
    | .coePushout i A B C f g r r' b =>
        .coePushout i (A.dshift (c + 1) k) (B.dshift (c + 1) k) (C.dshift (c + 1) k)
          (f.dshift (c + 1) k) (g.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (b.dshift c k)
    | .hcom A r r' φ j u b =>
        .hcom (A.dshift c k) (r.shift c k) (r'.shift c k) (φ.dshift c k) j (u.dshift (c + 1) k) (b.dshift c k)
    | .emptyRec x C u => .emptyRec x (C.dshift c k) (u.dshift c k)
    | .boolRec x C u u0 u1 => .boolRec x (C.dshift c k) (u.dshift c k) (u0.dshift c k) (u1.dshift c k)
    | .natRec x C z k' r s u => .natRec x (C.dshift c k) (z.dshift c k) k' r (s.dshift c k) (u.dshift c k)
    | .sumRec x C a u0 b v u => .sumRec x (C.dshift c k) a (u0.dshift c k) b (v.dshift c k) (u.dshift c k)
    | .listRec x C z h t' r col xs =>
        .listRec x (C.dshift c k) (z.dshift c k) h t' r (col.dshift c k) (xs.dshift c k)
    | .s1Rec x C b i l sc =>
        .s1Rec x (C.dshift c k) (b.dshift c k) i (l.dshift (c + 1) k) (sc.dshift c k)
    | .truncRec x C a f sq sc =>
        .truncRec x (C.dshift c k) a (f.dshift c k) (sq.dshift c k) (sc.dshift c k)
    | .idRec y p C A a0 d e =>
        .idRec y p (C.dshift c k) (A.dshift c k) (a0.dshift c k) (d.dshift c k) (e.dshift c k)
    | .quotRec x C a f eq tr sc =>
        .quotRec x (C.dshift c k) a (f.dshift c k) (eq.dshift c k) (tr.dshift c k) (sc.dshift c k)
    | .pushoutRec x M a fl b fr cp i fg sc =>
        .pushoutRec x (M.dshift c k) a (fl.dshift c k) b (fr.dshift c k)
          cp i (fg.dshift (c + 1) k) (sc.dshift c k)
    | .emeta mid ds ts => .emeta mid (ds.map (·.shift c k)) (ETm.dshiftList ts c k)
  termination_by structural t
end

mutual
  def ETm.tsubst1List (es : List ETm) (c : Nat) (val : ETm) : List ETm :=
    match es with
    | [] => []
    | x :: xs => x.tsubst1 c val :: ETm.tsubst1List xs c val
  termination_by structural es


  def ETm.tsubst1 (t : ETm) (c : Nat) (val : ETm) : ETm :=
    match t with
    | .leaf l => .leaf l
    | .unOp op a => .unOp op (a.tsubst1 c val)
    | .binOp op a b => .binOp op (a.tsubst1 c val) (b.tsubst1 c val)
    | .lvar idx =>
        if idx == c then val
        else if idx > c then .lvar (idx - 1)
        else .lvar idx
    | .loop r => .loop r
    | .squash x y r => .squash (x.tsubst1 c val) (y.tsubst1 c val) r
    | .pi m x A B => .pi m x (A.tsubst1 c val) (B.tsubst1 (c + 1) (val.tshift 0 1))
    | .sigma x A B => .sigma x (A.tsubst1 c val) (B.tsubst1 (c + 1) (val.tshift 0 1))
    | .pathP i A a0 a1 => .pathP i (A.tsubst1 c (val.dshift 0 1)) (a0.tsubst1 c val) (a1.tsubst1 c val)
    | .cPi x a b => .cPi x (a.tsubst1 c val) (b.tsubst1 (c + 1) (val.tshift 0 1))
    | .cSigma x a b => .cSigma x (a.tsubst1 c val) (b.tsubst1 (c + 1) (val.tshift 0 1))
    | .cPathP i a a0 a1 => .cPathP i (a.tsubst1 c (val.dshift 0 1)) (a0.tsubst1 c val) (a1.tsubst1 c val)
    | .id A a0 a1 => .id (A.tsubst1 c val) (a0.tsubst1 c val) (a1.tsubst1 c val)
    | .cId a a0 a1 => .cId (a.tsubst1 c val) (a0.tsubst1 c val) (a1.tsubst1 c val)
    | .idIn φ p => .idIn φ (p.tsubst1 c val)
    | .quot A x y R => .quot (A.tsubst1 c val) x y (R.tsubst1 (c + 2) (val.tshift 0 2))
    | .cQuot a x y r => .cQuot (a.tsubst1 c val) x y (r.tsubst1 (c + 2) (val.tshift 0 2))
    | .quotEq a0 a1 rel r => .quotEq (a0.tsubst1 c val) (a1.tsubst1 c val) (rel.tsubst1 c val) r
    | .quotTrunc x y p q r s =>
        .quotTrunc (x.tsubst1 c val) (y.tsubst1 c val) (p.tsubst1 c val) (q.tsubst1 c val) r s
    | .pushout A B C f g =>
        .pushout (A.tsubst1 c val) (B.tsubst1 c val) (C.tsubst1 c val) (f.tsubst1 c val) (g.tsubst1 c val)
    | .cPushout a b cp f g =>
        .cPushout (a.tsubst1 c val) (b.tsubst1 c val) (cp.tsubst1 c val) (f.tsubst1 c val) (g.tsubst1 c val)
    | .glueP f g cp r => .glueP (f.tsubst1 c val) (g.tsubst1 c val) (cp.tsubst1 c val) r
    | .lam x A b => .lam x (A.tsubst1 c val) (b.tsubst1 (c + 1) (val.tshift 0 1))
    | .plam i b => .plam i (b.tsubst1 c (val.dshift 0 1))
    | .papp p r => .papp (p.tsubst1 c val) r
    | .split φ a ψ b => .split φ (a.tsubst1 c val) ψ (b.tsubst1 c val)
    | .glue φ T e B => .glue φ (T.tsubst1 c val) (e.tsubst1 c val) (B.tsubst1 c val)
    | .cGlue φ a e b => .cGlue φ (a.tsubst1 c val) (e.tsubst1 c val) (b.tsubst1 c val)
    | .glueTm φ T e u B a =>
        .glueTm φ (T.tsubst1 c val) (e.tsubst1 c val) (u.tsubst1 c val) (B.tsubst1 c val) (a.tsubst1 c val)
    | .unglue φ e B g => .unglue φ (e.tsubst1 c val) (B.tsubst1 c val) (g.tsubst1 c val)
    | .com i A r r' φ j u b =>
        .com i (A.tsubst1 c (val.dshift 0 1)) r r' φ j (u.tsubst1 c (val.dshift 0 1)) (b.tsubst1 c val)
    | .fhcom A r r' φ j u b =>
        .fhcom (A.tsubst1 c val) r r' φ j (u.tsubst1 c (val.dshift 0 1)) (b.tsubst1 c val)
    | .coe i A r r' b => .coe i (A.tsubst1 c (val.dshift 0 1)) r r' (b.tsubst1 c val)
    | .coeTrunc i A r r' b => .coeTrunc i (A.tsubst1 c (val.dshift 0 1)) r r' (b.tsubst1 c val)
    | .coeId i A a0 a1 r r' b =>
        let vd := val.dshift 0 1
        .coeId i (A.tsubst1 c vd) (a0.tsubst1 c vd) (a1.tsubst1 c vd) r r' (b.tsubst1 c val)
    | .coeQuot i A x y R r r' b =>
        let vd := val.dshift 0 1
        .coeQuot i (A.tsubst1 c vd) x y (R.tsubst1 (c + 2) (vd.tshift 0 2)) r r' (b.tsubst1 c val)
    | .coePushout i A B C f g r r' b =>
        let vd := val.dshift 0 1
        .coePushout i (A.tsubst1 c vd) (B.tsubst1 c vd) (C.tsubst1 c vd)
          (f.tsubst1 c vd) (g.tsubst1 c vd) r r' (b.tsubst1 c val)
    | .hcom A r r' φ j u b =>
        .hcom (A.tsubst1 c val) r r' φ j (u.tsubst1 c (val.dshift 0 1)) (b.tsubst1 c val)
    | .emptyRec x C u => .emptyRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (u.tsubst1 c val)
    | .boolRec x C u u0 u1 =>
        .boolRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (u.tsubst1 c val) (u0.tsubst1 c val) (u1.tsubst1 c val)
    | .natRec x C z k' r s u =>
        .natRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (z.tsubst1 c val) k' r
          (s.tsubst1 (c + 2) (val.tshift 0 2)) (u.tsubst1 c val)
    | .sumRec x C a u0 b v u =>
        .sumRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) a (u0.tsubst1 (c + 1) (val.tshift 0 1))
          b (v.tsubst1 (c + 1) (val.tshift 0 1)) (u.tsubst1 c val)
    | .listRec x C z h t' r col xs =>
        .listRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (z.tsubst1 c val) h t' r
          (col.tsubst1 (c + 3) (val.tshift 0 3)) (xs.tsubst1 c val)
    | .s1Rec x C b i l sc =>
        .s1Rec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (b.tsubst1 c val) i
          (l.tsubst1 c (val.dshift 0 1)) (sc.tsubst1 c val)
    | .truncRec x C a f sq sc =>
        .truncRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) a (f.tsubst1 (c + 1) (val.tshift 0 1))
          (sq.tsubst1 c val) (sc.tsubst1 c val)
    | .idRec y p C A a0 d e =>
        .idRec y p (C.tsubst1 (c + 2) (val.tshift 0 2)) (A.tsubst1 c val) (a0.tsubst1 c val)
          (d.tsubst1 c val) (e.tsubst1 c val)
    | .quotRec x C a f eq tr sc =>
        .quotRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) a (f.tsubst1 (c + 1) (val.tshift 0 1))
          (eq.tsubst1 c val) (tr.tsubst1 c val) (sc.tsubst1 c val)
    | .pushoutRec x M a fl b fr cp i fg sc =>
        let v1 := val.tshift 0 1
        .pushoutRec x (M.tsubst1 (c + 1) v1) a (fl.tsubst1 (c + 1) v1) b (fr.tsubst1 (c + 1) v1)
          cp i (fg.tsubst1 (c + 1) ((val.dshift 0 1).tshift 0 1)) (sc.tsubst1 c val)
    | .emeta mid ds ts => .emeta mid ds (ETm.tsubst1List ts c val)
  termination_by structural t
end

mutual
  def ETm.dsubst1List (es : List ETm) (c : Nat) (r : EDim) : List ETm :=
    match es with
    | [] => []
    | x :: xs => x.dsubst1 c r :: ETm.dsubst1List xs c r
  termination_by structural es


  def ETm.dsubst1 (t : ETm) (c : Nat) (r : EDim) : ETm :=
    match t with
    | .leaf l => .leaf l
    | .unOp op a => .unOp op (a.dsubst1 c r)
    | .binOp op a b => .binOp op (a.dsubst1 c r) (b.dsubst1 c r)
    | .lvar idx => .lvar idx
    | .loop s => .loop (s.dsubst1 c r)
    | .squash x y s => .squash (x.dsubst1 c r) (y.dsubst1 c r) (s.dsubst1 c r)
    | .pi m x A B => .pi m x (A.dsubst1 c r) (B.dsubst1 c r)
    | .sigma x A B => .sigma x (A.dsubst1 c r) (B.dsubst1 c r)
    | .pathP i A a0 a1 => .pathP i (A.dsubst1 (c + 1) (r.shift 0 1)) (a0.dsubst1 c r) (a1.dsubst1 c r)
    | .cPi x a b => .cPi x (a.dsubst1 c r) (b.dsubst1 c r)
    | .cSigma x a b => .cSigma x (a.dsubst1 c r) (b.dsubst1 c r)
    | .cPathP i a a0 a1 => .cPathP i (a.dsubst1 (c + 1) (r.shift 0 1)) (a0.dsubst1 c r) (a1.dsubst1 c r)
    | .id A a0 a1 => .id (A.dsubst1 c r) (a0.dsubst1 c r) (a1.dsubst1 c r)
    | .cId a a0 a1 => .cId (a.dsubst1 c r) (a0.dsubst1 c r) (a1.dsubst1 c r)
    | .idIn φ p => .idIn (φ.dsubst1 c r) (p.dsubst1 c r)
    | .quot A x y R => .quot (A.dsubst1 c r) x y (R.dsubst1 c r)
    | .cQuot a x y rel => .cQuot (a.dsubst1 c r) x y (rel.dsubst1 c r)
    | .quotEq a0 a1 rel s => .quotEq (a0.dsubst1 c r) (a1.dsubst1 c r) (rel.dsubst1 c r) (s.dsubst1 c r)
    | .quotTrunc x y p q s1 s2 =>
        .quotTrunc (x.dsubst1 c r) (y.dsubst1 c r) (p.dsubst1 c r) (q.dsubst1 c r) (s1.dsubst1 c r) (s2.dsubst1 c r)
    | .pushout A B C f g =>
        .pushout (A.dsubst1 c r) (B.dsubst1 c r) (C.dsubst1 c r) (f.dsubst1 c r) (g.dsubst1 c r)
    | .cPushout a b cp f g =>
        .cPushout (a.dsubst1 c r) (b.dsubst1 c r) (cp.dsubst1 c r) (f.dsubst1 c r) (g.dsubst1 c r)
    | .glueP f g cp s => .glueP (f.dsubst1 c r) (g.dsubst1 c r) (cp.dsubst1 c r) (s.dsubst1 c r)
    | .lam x A b => .lam x (A.dsubst1 c r) (b.dsubst1 c r)
    | .plam i b => .plam i (b.dsubst1 (c + 1) (r.shift 0 1))
    | .papp p s => .papp (p.dsubst1 c r) (s.dsubst1 c r)
    | .split φ a ψ b => .split (φ.dsubst1 c r) (a.dsubst1 c r) (ψ.dsubst1 c r) (b.dsubst1 c r)
    | .glue φ T e B => .glue (φ.dsubst1 c r) (T.dsubst1 c r) (e.dsubst1 c r) (B.dsubst1 c r)
    | .cGlue φ a e b => .cGlue (φ.dsubst1 c r) (a.dsubst1 c r) (e.dsubst1 c r) (b.dsubst1 c r)
    | .glueTm φ T e u B a =>
        .glueTm (φ.dsubst1 c r) (T.dsubst1 c r) (e.dsubst1 c r) (u.dsubst1 c r) (B.dsubst1 c r) (a.dsubst1 c r)
    | .unglue φ e B g => .unglue (φ.dsubst1 c r) (e.dsubst1 c r) (B.dsubst1 c r) (g.dsubst1 c r)
    | .com i A s s' φ j u b =>
        .com i (A.dsubst1 (c + 1) (r.shift 0 1)) (s.dsubst1 c r) (s'.dsubst1 c r) (φ.dsubst1 c r) j
          (u.dsubst1 (c + 1) (r.shift 0 1)) (b.dsubst1 c r)
    | .fhcom A s s' φ j u b =>
        .fhcom (A.dsubst1 c r) (s.dsubst1 c r) (s'.dsubst1 c r) (φ.dsubst1 c r) j
          (u.dsubst1 (c + 1) (r.shift 0 1)) (b.dsubst1 c r)
    | .coe i A s s' b => .coe i (A.dsubst1 (c + 1) (r.shift 0 1)) (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
    | .coeTrunc i A s s' b => .coeTrunc i (A.dsubst1 (c + 1) (r.shift 0 1)) (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
    | .coeId i A a0 a1 s s' b =>
        let r1 := r.shift 0 1
        .coeId i (A.dsubst1 (c + 1) r1) (a0.dsubst1 (c + 1) r1) (a1.dsubst1 (c + 1) r1)
          (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
    | .coeQuot i A x y R s s' b =>
        let r1 := r.shift 0 1
        .coeQuot i (A.dsubst1 (c + 1) r1) x y (R.dsubst1 (c + 1) r1) (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
    | .coePushout i A B C f g s s' b =>
        let r1 := r.shift 0 1
        .coePushout i (A.dsubst1 (c + 1) r1) (B.dsubst1 (c + 1) r1) (C.dsubst1 (c + 1) r1)
          (f.dsubst1 (c + 1) r1) (g.dsubst1 (c + 1) r1) (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
    | .hcom A s s' φ j u b =>
        .hcom (A.dsubst1 c r) (s.dsubst1 c r) (s'.dsubst1 c r) (φ.dsubst1 c r) j
          (u.dsubst1 (c + 1) (r.shift 0 1)) (b.dsubst1 c r)
    | .emptyRec x C u => .emptyRec x (C.dsubst1 c r) (u.dsubst1 c r)
    | .boolRec x C u u0 u1 => .boolRec x (C.dsubst1 c r) (u.dsubst1 c r) (u0.dsubst1 c r) (u1.dsubst1 c r)
    | .natRec x C z k' r' s u => .natRec x (C.dsubst1 c r) (z.dsubst1 c r) k' r' (s.dsubst1 c r) (u.dsubst1 c r)
    | .sumRec x C a u0 b v u => .sumRec x (C.dsubst1 c r) a (u0.dsubst1 c r) b (v.dsubst1 c r) (u.dsubst1 c r)
    | .listRec x C z h t' r' col xs =>
        .listRec x (C.dsubst1 c r) (z.dsubst1 c r) h t' r' (col.dsubst1 c r) (xs.dsubst1 c r)
    | .s1Rec x C b i l sc =>
        .s1Rec x (C.dsubst1 c r) (b.dsubst1 c r) i (l.dsubst1 (c + 1) (r.shift 0 1)) (sc.dsubst1 c r)
    | .truncRec x C a f sq sc =>
        .truncRec x (C.dsubst1 c r) a (f.dsubst1 c r) (sq.dsubst1 c r) (sc.dsubst1 c r)
    | .idRec y p C A a0 d e =>
        .idRec y p (C.dsubst1 c r) (A.dsubst1 c r) (a0.dsubst1 c r) (d.dsubst1 c r) (e.dsubst1 c r)
    | .quotRec x C a f eq tr sc =>
        .quotRec x (C.dsubst1 c r) a (f.dsubst1 c r) (eq.dsubst1 c r) (tr.dsubst1 c r) (sc.dsubst1 c r)
    | .pushoutRec x M a fl b fr cp i fg sc =>
        .pushoutRec x (M.dsubst1 c r) a (fl.dsubst1 c r) b (fr.dsubst1 c r)
          cp i (fg.dsubst1 (c + 1) (r.shift 0 1)) (sc.dsubst1 c r)
    | .emeta mid ds ts => .emeta mid (ds.map (·.dsubst1 c r)) (ETm.dsubst1List ts c r)

  termination_by structural t
end

/-- Lift a dimension spine under one dimension binder. -/
@[inline] private def liftDSpine1 (ds : List EDim) : List EDim :=
  .var 0 :: ds.map (·.shift 0 1)

/-- Shift every term in a spine by one dimension binder. -/
@[inline] private def dshiftTSpine1 (ts : List ETm) : List ETm :=
  ETm.dshiftList ts 0 1

/-- Lift a term spine under one term binder. -/
@[inline] private def liftTSpine1 (ts : List ETm) : List ETm :=
  .lvar 0 :: ETm.tshiftList ts 0 1

mutual
  def ETm.instSpineList (es : List ETm) (ds : List EDim) (ts : List ETm) : List ETm :=
    match es with
    | [] => []
    | x :: xs => x.instSpine ds ts :: ETm.instSpineList xs ds ts
  termination_by structural es

  /-- Simultaneous dimension + term spine instantiation for unfolding a solved metavariable body. -/
  def ETm.instSpine (t : ETm) (ds : List EDim) (ts : List ETm) : ETm :=
    match t with
    | .leaf l => .leaf l
    | .unOp op a => .unOp op (a.instSpine ds ts)
    | .binOp op a b => .binOp op (a.instSpine ds ts) (b.instSpine ds ts)
    | .lvar idx => ts.getD idx (.lvar idx)
    | .loop r => .loop (r.applySpine ds)
    | .squash x y r => .squash (x.instSpine ds ts) (y.instSpine ds ts) (r.applySpine ds)
    | .pi m x A B => .pi m x (A.instSpine ds ts) (B.instSpine ds (liftTSpine1 ts))
    | .sigma x A B => .sigma x (A.instSpine ds ts) (B.instSpine ds (liftTSpine1 ts))
    | .pathP i A a0 a1 => .pathP i (A.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (a0.instSpine ds ts) (a1.instSpine ds ts)
    | .cPi x a b => .cPi x (a.instSpine ds ts) (b.instSpine ds (liftTSpine1 ts))
    | .cSigma x a b => .cSigma x (a.instSpine ds ts) (b.instSpine ds (liftTSpine1 ts))
    | .cPathP i a a0 a1 => .cPathP i (a.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (a0.instSpine ds ts) (a1.instSpine ds ts)
    | .id A a0 a1 => .id (A.instSpine ds ts) (a0.instSpine ds ts) (a1.instSpine ds ts)
    | .cId a a0 a1 => .cId (a.instSpine ds ts) (a0.instSpine ds ts) (a1.instSpine ds ts)
    | .idIn φ p => .idIn (φ.applySpine ds) (p.instSpine ds ts)
    | .quot A x y R =>
        let ts2 := .lvar 0 :: .lvar 1 :: ts.map (·.tshift 0 2)
        .quot (A.instSpine ds ts) x y (R.instSpine ds ts2)
    | .cQuot a x y r =>
        let ts2 := .lvar 0 :: .lvar 1 :: ts.map (·.tshift 0 2)
        .cQuot (a.instSpine ds ts) x y (r.instSpine ds ts2)
    | .quotEq a0 a1 rel r =>
        .quotEq (a0.instSpine ds ts) (a1.instSpine ds ts) (rel.instSpine ds ts) (r.applySpine ds)
    | .quotTrunc x y p q r s =>
        .quotTrunc (x.instSpine ds ts) (y.instSpine ds ts) (p.instSpine ds ts) (q.instSpine ds ts)
          (r.applySpine ds) (s.applySpine ds)
    | .pushout A B C f g =>
        .pushout (A.instSpine ds ts) (B.instSpine ds ts) (C.instSpine ds ts)
          (f.instSpine ds ts) (g.instSpine ds ts)
    | .cPushout a b c f g =>
        .cPushout (a.instSpine ds ts) (b.instSpine ds ts) (c.instSpine ds ts)
          (f.instSpine ds ts) (g.instSpine ds ts)
    | .glueP f g c r =>
        .glueP (f.instSpine ds ts) (g.instSpine ds ts) (c.instSpine ds ts) (r.applySpine ds)
    | .lam x A b => .lam x (A.instSpine ds ts) (b.instSpine ds (liftTSpine1 ts))
    | .plam i b => .plam i (b.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts))
    | .papp p r => .papp (p.instSpine ds ts) (r.applySpine ds)
    | .split φ a ψ b => .split (φ.applySpine ds) (a.instSpine ds ts) (ψ.applySpine ds) (b.instSpine ds ts)
    | .glue φ T e B => .glue (φ.applySpine ds) (T.instSpine ds ts) (e.instSpine ds ts) (B.instSpine ds ts)
    | .cGlue φ a e b => .cGlue (φ.applySpine ds) (a.instSpine ds ts) (e.instSpine ds ts) (b.instSpine ds ts)
    | .glueTm φ T e u B a =>
        .glueTm (φ.applySpine ds) (T.instSpine ds ts) (e.instSpine ds ts) (u.instSpine ds ts)
          (B.instSpine ds ts) (a.instSpine ds ts)
    | .unglue φ e B g => .unglue (φ.applySpine ds) (e.instSpine ds ts) (B.instSpine ds ts) (g.instSpine ds ts)
    | .com i A r r' φ j u b =>
        .com i (A.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (r.applySpine ds) (r'.applySpine ds) (φ.applySpine ds) j
          (u.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (b.instSpine ds ts)
    | .fhcom A r r' φ j u b =>
        .fhcom (A.instSpine ds ts) (r.applySpine ds) (r'.applySpine ds) (φ.applySpine ds) j
          (u.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (b.instSpine ds ts)
    | .coe i A r r' b => .coe i (A.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
    | .coeTrunc i A r r' b => .coeTrunc i (A.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
    | .coeId i A a0 a1 r r' b =>
        .coeId i (A.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (a0.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (a1.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts))
          (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
    | .coeQuot i A x y R r r' b =>
        let ts2D := .lvar 0 :: .lvar 1 :: ts.map (fun e => (e.dshift 0 1).tshift 0 2)
        .coeQuot i (A.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) x y (R.instSpine (liftDSpine1 ds) ts2D)
          (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
    | .coePushout i A B C f g r r' b =>
        .coePushout i (A.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (B.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (C.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts))
          (f.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (g.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts))
          (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
    | .hcom A r r' φ j u b =>
        .hcom (A.instSpine ds ts) (r.applySpine ds) (r'.applySpine ds) (φ.applySpine ds) j
          (u.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (b.instSpine ds ts)
    | .emptyRec x C u => .emptyRec x (C.instSpine ds (liftTSpine1 ts)) (u.instSpine ds ts)
    | .boolRec x C u u0 u1 => .boolRec x (C.instSpine ds (liftTSpine1 ts)) (u.instSpine ds ts) (u0.instSpine ds ts) (u1.instSpine ds ts)
    | .natRec x C z k' r s u =>
        let ts2 := .lvar 0 :: .lvar 1 :: ts.map (·.tshift 0 2)
        .natRec x (C.instSpine ds (liftTSpine1 ts)) (z.instSpine ds ts) k' r (s.instSpine ds ts2) (u.instSpine ds ts)
    | .sumRec x C a u0 b v u =>
        .sumRec x (C.instSpine ds (liftTSpine1 ts)) a (u0.instSpine ds (liftTSpine1 ts)) b (v.instSpine ds (liftTSpine1 ts)) (u.instSpine ds ts)
    | .listRec x C z h t' r col xs =>
        let ts3 := .lvar 0 :: .lvar 1 :: .lvar 2 :: ts.map (·.tshift 0 3)
        .listRec x (C.instSpine ds (liftTSpine1 ts)) (z.instSpine ds ts) h t' r (col.instSpine ds ts3) (xs.instSpine ds ts)
    | .s1Rec x C b i l sc =>
        .s1Rec x (C.instSpine ds (liftTSpine1 ts)) (b.instSpine ds ts) i (l.instSpine (liftDSpine1 ds) (dshiftTSpine1 ts)) (sc.instSpine ds ts)
    | .truncRec x C a f sq sc =>
        .truncRec x (C.instSpine ds (liftTSpine1 ts)) a (f.instSpine ds (liftTSpine1 ts)) (sq.instSpine ds ts) (sc.instSpine ds ts)
    | .idRec y p C A a0 d e =>
        let ts2 := .lvar 0 :: .lvar 1 :: ts.map (·.tshift 0 2)
        .idRec y p (C.instSpine ds ts2) (A.instSpine ds ts) (a0.instSpine ds ts)
          (d.instSpine ds ts) (e.instSpine ds ts)
    | .quotRec x C a f eq tr sc =>
        .quotRec x (C.instSpine ds (liftTSpine1 ts)) a (f.instSpine ds (liftTSpine1 ts)) (eq.instSpine ds ts)
          (tr.instSpine ds ts) (sc.instSpine ds ts)
    | .pushoutRec x M a fl b fr cp i fg sc =>
        let ts1D := .lvar 0 :: ts.map (fun e => (e.dshift 0 1).tshift 0 1)
        .pushoutRec x (M.instSpine ds (liftTSpine1 ts)) a (fl.instSpine ds (liftTSpine1 ts)) b (fr.instSpine ds (liftTSpine1 ts))
          cp i (fg.instSpine (liftDSpine1 ds) ts1D) (sc.instSpine ds ts)
    | .emeta mid ds' ts' => .emeta mid (ds'.map (·.applySpine ds)) (ETm.instSpineList ts' ds ts)

  termination_by structural t
end

mutual
  def ETm.countVarList (ts : List ETm) (target : Nat) : Nat :=
    match ts with
    | [] => 0
    | x :: xs => x.countVar target + ETm.countVarList xs target
  termination_by structural ts

  /-- Count occurrences of `.lvar target` inside `t` (for dual `let` sharing vs. zeta lowering). -/
  def ETm.countVar (t : ETm) (target : Nat) : Nat :=
    match t with
    | .leaf _ => 0
    | .unOp _ a => a.countVar target
    | .binOp _ a b => a.countVar target + b.countVar target
    | .lvar k => if k == target then 1 else 0
    | .loop _ => 0
    | .squash x y _ => x.countVar target + y.countVar target
    | .pi _ _ A B => A.countVar target + B.countVar (target + 1)
    | .sigma _ A B => A.countVar target + B.countVar (target + 1)
    | .pathP _ A a0 a1 => A.countVar target + a0.countVar target + a1.countVar target
    | .cPi _ a b => a.countVar target + b.countVar (target + 1)
    | .cSigma _ a b => a.countVar target + b.countVar (target + 1)
    | .cPathP _ a a0 a1 => a.countVar target + a0.countVar target + a1.countVar target
    | .id A a0 a1 => A.countVar target + a0.countVar target + a1.countVar target
    | .cId a a0 a1 => a.countVar target + a0.countVar target + a1.countVar target
    | .idIn _ p => p.countVar target
    | .quot A _ _ R => A.countVar target + R.countVar (target + 2)
    | .cQuot a _ _ r => a.countVar target + r.countVar (target + 2)
    | .quotEq a0 a1 rel _ => a0.countVar target + a1.countVar target + rel.countVar target
    | .quotTrunc x y p q _ _ => x.countVar target + y.countVar target + p.countVar target + q.countVar target
    | .pushout A B C f g => A.countVar target + B.countVar target + C.countVar target + f.countVar target + g.countVar target
    | .cPushout a b c f g => a.countVar target + b.countVar target + c.countVar target + f.countVar target + g.countVar target
    | .glueP f g c _ => f.countVar target + g.countVar target + c.countVar target
    | .lam _ A body => A.countVar target + body.countVar (target + 1)
    | .plam _ body => body.countVar target
    | .papp p _ => p.countVar target
    | .split _ t _ u => t.countVar target + u.countVar target
    | .glue _ T e B => T.countVar target + e.countVar target + B.countVar target
    | .cGlue _ t e b => t.countVar target + e.countVar target + b.countVar target
    | .glueTm _ T e t B a => T.countVar target + e.countVar target + t.countVar target + B.countVar target + a.countVar target
    | .unglue _ e B g => e.countVar target + B.countVar target + g.countVar target
    | .com _ A _ _ _ _ t b => A.countVar target + t.countVar target + b.countVar target
    | .fhcom A _ _ _ _ t b => A.countVar target + t.countVar target + b.countVar target
    | .coe _ A _ _ b => A.countVar target + b.countVar target
    | .coeTrunc _ A _ _ b => A.countVar target + b.countVar target
    | .coeId _ A a0 a1 _ _ b => A.countVar target + a0.countVar target + a1.countVar target + b.countVar target
    | .coeQuot _ A _ _ R _ _ b => A.countVar target + R.countVar (target + 2) + b.countVar target
    | .coePushout _ A B C f g _ _ b => A.countVar target + B.countVar target + C.countVar target + f.countVar target + g.countVar target + b.countVar target
    | .hcom A _ _ _ _ t b => A.countVar target + t.countVar target + b.countVar target
    | .emptyRec _ C u => C.countVar (target + 1) + u.countVar target
    | .boolRec _ C u u0 u1 => C.countVar (target + 1) + u.countVar target + u0.countVar target + u1.countVar target
    | .natRec _ C z _ _ s u => C.countVar (target + 1) + z.countVar target + s.countVar (target + 2) + u.countVar target
    | .sumRec _ C _ u0 _ v u => C.countVar (target + 1) + u0.countVar (target + 1) + v.countVar (target + 1) + u.countVar target
    | .listRec _ C z _ _ _ col xs => C.countVar (target + 1) + z.countVar target + col.countVar (target + 3) + xs.countVar target
    | .s1Rec _ C b _ l sc => C.countVar (target + 1) + b.countVar target + l.countVar target + sc.countVar target
    | .truncRec _ C _ f sq sc => C.countVar (target + 1) + f.countVar (target + 1) + sq.countVar target + sc.countVar target
    | .idRec _ _ C A a0 d e => C.countVar (target + 2) + A.countVar target + a0.countVar target + d.countVar target + e.countVar target
    | .quotRec _ C _ f eq tr sc => C.countVar (target + 1) + f.countVar (target + 1) + eq.countVar target + tr.countVar target + sc.countVar target
    | .pushoutRec _ M _ fl _ fr _ _ fg sc => M.countVar (target + 1) + fl.countVar (target + 1) + fr.countVar (target + 1) + fg.countVar (target + 1) + sc.countVar target
    | .emeta _ _ ts => ETm.countVarList ts target
  termination_by structural t
end

mutual
  def ETm.abstractVarList (es : List ETm) (depth targetIdx : Nat) : List ETm :=
    match es with
    | [] => []
    | x :: xs => x.abstractVar depth targetIdx :: ETm.abstractVarList xs depth targetIdx
  termination_by structural es

  def ETm.abstractVar (t : ETm) (depth targetIdx : Nat) : ETm :=
    match t with
    | .leaf l => .leaf l
    | .loop r => .loop r
    | .squash x y r => .squash (x.abstractVar depth targetIdx) (y.abstractVar depth targetIdx) r
    | .lvar k =>
        if k == targetIdx + depth then .lvar depth
        else if k < depth then .lvar k
        else .lvar (k + 1)
    | .unOp op a => .unOp op (a.abstractVar depth targetIdx)
    | .binOp op a b => .binOp op (a.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
    | .pi m x a b => .pi m x (a.abstractVar depth targetIdx) (b.abstractVar (depth + 1) targetIdx)
    | .sigma x a b => .sigma x (a.abstractVar depth targetIdx) (b.abstractVar (depth + 1) targetIdx)
    | .cPi x a b => .cPi x (a.abstractVar depth targetIdx) (b.abstractVar (depth + 1) targetIdx)
    | .cSigma x a b => .cSigma x (a.abstractVar depth targetIdx) (b.abstractVar (depth + 1) targetIdx)
    | .lam x a b => .lam x (a.abstractVar depth targetIdx) (b.abstractVar (depth + 1) targetIdx)
    | .plam i b => .plam i (b.abstractVar depth targetIdx)
    | .papp p r => .papp (p.abstractVar depth targetIdx) r
    | .pathP i A a0 a1 =>
        .pathP i (A.abstractVar depth targetIdx) (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx)
    | .cPathP i a a0 a1 =>
        .cPathP i (a.abstractVar depth targetIdx) (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx)
    | .id A a0 a1 =>
        .id (A.abstractVar depth targetIdx) (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx)
    | .cId a a0 a1 =>
        .cId (a.abstractVar depth targetIdx) (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx)
    | .idIn φ p => .idIn φ (p.abstractVar depth targetIdx)
    | .quot A x y R => .quot (A.abstractVar depth targetIdx) x y (R.abstractVar (depth + 2) targetIdx)
    | .cQuot a x y r => .cQuot (a.abstractVar depth targetIdx) x y (r.abstractVar (depth + 2) targetIdx)
    | .quotEq a0 a1 rel r =>
        .quotEq (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx) (rel.abstractVar depth targetIdx) r
    | .quotTrunc x y p q r s =>
        .quotTrunc (x.abstractVar depth targetIdx) (y.abstractVar depth targetIdx)
          (p.abstractVar depth targetIdx) (q.abstractVar depth targetIdx) r s
    | .pushout A B C f g =>
        .pushout (A.abstractVar depth targetIdx) (B.abstractVar depth targetIdx)
          (C.abstractVar depth targetIdx) (f.abstractVar depth targetIdx) (g.abstractVar depth targetIdx)
    | .cPushout a b c f g =>
        .cPushout (a.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
          (c.abstractVar depth targetIdx) (f.abstractVar depth targetIdx) (g.abstractVar depth targetIdx)
    | .glueP f g c r =>
        .glueP (f.abstractVar depth targetIdx) (g.abstractVar depth targetIdx) (c.abstractVar depth targetIdx) r
    | .split φ a ψ b => .split φ (a.abstractVar depth targetIdx) ψ (b.abstractVar depth targetIdx)
    | .glue φ T e B => .glue φ (T.abstractVar depth targetIdx) (e.abstractVar depth targetIdx) (B.abstractVar depth targetIdx)
    | .cGlue φ a e b => .cGlue φ (a.abstractVar depth targetIdx) (e.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
    | .glueTm φ T e u B a =>
        .glueTm φ (T.abstractVar depth targetIdx) (e.abstractVar depth targetIdx)
          (u.abstractVar depth targetIdx) (B.abstractVar depth targetIdx) (a.abstractVar depth targetIdx)
    | .unglue φ e B g => .unglue φ (e.abstractVar depth targetIdx) (B.abstractVar depth targetIdx) (g.abstractVar depth targetIdx)
    | .com i A r r' φ j u b =>
        .com i (A.abstractVar depth targetIdx) r r' φ j (u.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
    | .fhcom A r r' φ j u b =>
        .fhcom (A.abstractVar depth targetIdx) r r' φ j (u.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
    | .coe i A r r' b => .coe i (A.abstractVar depth targetIdx) r r' (b.abstractVar depth targetIdx)
    | .coeTrunc i A r r' b => .coeTrunc i (A.abstractVar depth targetIdx) r r' (b.abstractVar depth targetIdx)
    | .coeId i A a0 a1 r r' b =>
        .coeId i (A.abstractVar depth targetIdx) (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx)
          r r' (b.abstractVar depth targetIdx)
    | .coeQuot i A x y R r r' b =>
        .coeQuot i (A.abstractVar depth targetIdx) x y (R.abstractVar (depth + 2) targetIdx)
          r r' (b.abstractVar depth targetIdx)
    | .coePushout i A B C f g r r' b =>
        .coePushout i (A.abstractVar depth targetIdx) (B.abstractVar depth targetIdx)
          (C.abstractVar depth targetIdx) (f.abstractVar depth targetIdx) (g.abstractVar depth targetIdx)
          r r' (b.abstractVar depth targetIdx)
    | .hcom A r r' φ j u b =>
        .hcom (A.abstractVar depth targetIdx) r r' φ j (u.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
    | .emptyRec x C u => .emptyRec x (C.abstractVar (depth + 1) targetIdx) (u.abstractVar depth targetIdx)
    | .boolRec x C u u0 u1 =>
        .boolRec x (C.abstractVar (depth + 1) targetIdx) (u.abstractVar depth targetIdx)
          (u0.abstractVar depth targetIdx) (u1.abstractVar depth targetIdx)
    | .natRec x C z k r s u =>
        .natRec x (C.abstractVar (depth + 1) targetIdx) (z.abstractVar depth targetIdx) k r
          (s.abstractVar (depth + 2) targetIdx) (u.abstractVar depth targetIdx)
    | .sumRec x C a u0 b v u =>
        .sumRec x (C.abstractVar (depth + 1) targetIdx) a (u0.abstractVar (depth + 1) targetIdx)
          b (v.abstractVar (depth + 1) targetIdx) (u.abstractVar depth targetIdx)
    | .listRec x C z h t' r col xs =>
        .listRec x (C.abstractVar (depth + 1) targetIdx) (z.abstractVar depth targetIdx) h t' r
          (col.abstractVar (depth + 3) targetIdx) (xs.abstractVar depth targetIdx)
    | .s1Rec x C b i l sc =>
        .s1Rec x (C.abstractVar (depth + 1) targetIdx) (b.abstractVar depth targetIdx) i
          (l.abstractVar depth targetIdx) (sc.abstractVar depth targetIdx)
    | .truncRec x C a f sq sc =>
        .truncRec x (C.abstractVar (depth + 1) targetIdx) a (f.abstractVar (depth + 1) targetIdx)
          (sq.abstractVar depth targetIdx) (sc.abstractVar depth targetIdx)
    | .idRec y p C A a0 d e =>
        .idRec y p (C.abstractVar (depth + 2) targetIdx) (A.abstractVar depth targetIdx)
          (a0.abstractVar depth targetIdx) (d.abstractVar depth targetIdx) (e.abstractVar depth targetIdx)
    | .quotRec x C a f eq tr sc =>
        .quotRec x (C.abstractVar (depth + 1) targetIdx) a (f.abstractVar (depth + 1) targetIdx)
          (eq.abstractVar depth targetIdx) (tr.abstractVar depth targetIdx) (sc.abstractVar depth targetIdx)
    | .pushoutRec x M a fl b fr cp i fg sc =>
        .pushoutRec x (M.abstractVar (depth + 1) targetIdx) a (fl.abstractVar (depth + 1) targetIdx)
          b (fr.abstractVar (depth + 1) targetIdx) cp i (fg.abstractVar (depth + 1) targetIdx)
          (sc.abstractVar depth targetIdx)
    | .emeta mid ds ts => .emeta mid ds (ETm.abstractVarList ts depth targetIdx)

  termination_by structural t
end

mutual
  def ETm.occursMetaList (ts : List ETm) (id : Nat) : Bool :=
    match ts with
    | [] => false
    | x :: xs => x.occursMeta id || ETm.occursMetaList xs id
  termination_by structural ts

  /-- Occurs check for metavariable `id` inside `t`. -/
  def ETm.occursMeta (t : ETm) (id : Nat) : Bool :=
    match t with
    | .leaf _ => false
    | .unOp _ a => a.occursMeta id
    | .binOp _ a b => a.occursMeta id || b.occursMeta id
    | .lvar _ => false
    | .loop _ => false
    | .squash x y _ => x.occursMeta id || y.occursMeta id
    | .pi _ _ A B => A.occursMeta id || B.occursMeta id
    | .sigma _ A B => A.occursMeta id || B.occursMeta id
    | .pathP _ A a0 a1 => A.occursMeta id || a0.occursMeta id || a1.occursMeta id
    | .cPi _ a b => a.occursMeta id || b.occursMeta id
    | .cSigma _ a b => a.occursMeta id || b.occursMeta id
    | .cPathP _ a a0 a1 => a.occursMeta id || a0.occursMeta id || a1.occursMeta id
    | .id A a0 a1 => A.occursMeta id || a0.occursMeta id || a1.occursMeta id
    | .cId a a0 a1 => a.occursMeta id || a0.occursMeta id || a1.occursMeta id
    | .idIn _ p => p.occursMeta id
    | .quot A _ _ R => A.occursMeta id || R.occursMeta id
    | .cQuot a _ _ r => a.occursMeta id || r.occursMeta id
    | .quotEq a0 a1 rel _ => a0.occursMeta id || a1.occursMeta id || rel.occursMeta id
    | .quotTrunc x y p q _ _ => x.occursMeta id || y.occursMeta id || p.occursMeta id || q.occursMeta id
    | .pushout A B C f g => A.occursMeta id || B.occursMeta id || C.occursMeta id || f.occursMeta id || g.occursMeta id
    | .cPushout a b c f g => a.occursMeta id || b.occursMeta id || c.occursMeta id || f.occursMeta id || g.occursMeta id
    | .glueP f g c _ => f.occursMeta id || g.occursMeta id || c.occursMeta id
    | .lam _ A body => A.occursMeta id || body.occursMeta id
    | .plam _ body => body.occursMeta id
    | .papp p _ => p.occursMeta id
    | .split _ t _ u => t.occursMeta id || u.occursMeta id
    | .glue _ T e B => T.occursMeta id || e.occursMeta id || B.occursMeta id
    | .cGlue _ t e b => t.occursMeta id || e.occursMeta id || b.occursMeta id
    | .glueTm _ T e t B a => T.occursMeta id || e.occursMeta id || t.occursMeta id || B.occursMeta id || a.occursMeta id
    | .unglue _ e B g => e.occursMeta id || B.occursMeta id || g.occursMeta id
    | .com _ A _ _ _ _ t b => A.occursMeta id || t.occursMeta id || b.occursMeta id
    | .fhcom A _ _ _ _ t b => A.occursMeta id || t.occursMeta id || b.occursMeta id
    | .coe _ A _ _ b => A.occursMeta id || b.occursMeta id
    | .coeTrunc _ A _ _ b => A.occursMeta id || b.occursMeta id
    | .coeId _ A a0 a1 _ _ b => A.occursMeta id || a0.occursMeta id || a1.occursMeta id || b.occursMeta id
    | .coeQuot _ A _ _ R _ _ b => A.occursMeta id || R.occursMeta id || b.occursMeta id
    | .coePushout _ A B C f g _ _ b => A.occursMeta id || B.occursMeta id || C.occursMeta id || f.occursMeta id || g.occursMeta id || b.occursMeta id
    | .hcom A _ _ _ _ t b => A.occursMeta id || t.occursMeta id || b.occursMeta id
    | .emptyRec _ C u => C.occursMeta id || u.occursMeta id
    | .boolRec _ C u u0 u1 => C.occursMeta id || u.occursMeta id || u0.occursMeta id || u1.occursMeta id
    | .natRec _ C z _ _ s u => C.occursMeta id || z.occursMeta id || s.occursMeta id || u.occursMeta id
    | .sumRec _ C _ u0 _ v u => C.occursMeta id || u0.occursMeta id || v.occursMeta id || u.occursMeta id
    | .listRec _ C z _ _ _ col xs => C.occursMeta id || z.occursMeta id || col.occursMeta id || xs.occursMeta id
    | .s1Rec _ C b _ l sc => C.occursMeta id || b.occursMeta id || l.occursMeta id || sc.occursMeta id
    | .truncRec _ C _ f sq sc => C.occursMeta id || f.occursMeta id || sq.occursMeta id || sc.occursMeta id
    | .idRec _ _ C A a0 d e => C.occursMeta id || A.occursMeta id || a0.occursMeta id || d.occursMeta id || e.occursMeta id
    | .quotRec _ C _ f eq tr sc => C.occursMeta id || f.occursMeta id || eq.occursMeta id || tr.occursMeta id || sc.occursMeta id
    | .pushoutRec _ M _ fl _ fr _ _ fg sc => M.occursMeta id || fl.occursMeta id || fr.occursMeta id || fg.occursMeta id || sc.occursMeta id
    | .emeta id' _ ts => id' == id || ETm.occursMetaList ts id
  termination_by structural t
end

/-- Check whether `t` contains any remaining `emeta`. -/
def ETm.hasAnyMeta (t : ETm) : Bool :=
  match t with
  | .leaf _ => false
  | .unOp _ a => a.hasAnyMeta
  | .binOp _ a b => a.hasAnyMeta || b.hasAnyMeta
  | .lvar _ => false
  | .loop _ => false
  | .squash x y _ => x.hasAnyMeta || y.hasAnyMeta
  | .pi _ _ A B => A.hasAnyMeta || B.hasAnyMeta
  | .sigma _ A B => A.hasAnyMeta || B.hasAnyMeta
  | .pathP _ A a0 a1 => A.hasAnyMeta || a0.hasAnyMeta || a1.hasAnyMeta
  | .cPi _ a b => a.hasAnyMeta || b.hasAnyMeta
  | .cSigma _ a b => a.hasAnyMeta || b.hasAnyMeta
  | .cPathP _ a a0 a1 => a.hasAnyMeta || a0.hasAnyMeta || a1.hasAnyMeta
  | .id A a0 a1 => A.hasAnyMeta || a0.hasAnyMeta || a1.hasAnyMeta
  | .cId a a0 a1 => a.hasAnyMeta || a0.hasAnyMeta || a1.hasAnyMeta
  | .idIn _ p => p.hasAnyMeta
  | .quot A _ _ R => A.hasAnyMeta || R.hasAnyMeta
  | .cQuot a _ _ r => a.hasAnyMeta || r.hasAnyMeta
  | .quotEq a0 a1 rel _ => a0.hasAnyMeta || a1.hasAnyMeta || rel.hasAnyMeta
  | .quotTrunc x y p q _ _ => x.hasAnyMeta || y.hasAnyMeta || p.hasAnyMeta || q.hasAnyMeta
  | .pushout A B C f g => A.hasAnyMeta || B.hasAnyMeta || C.hasAnyMeta || f.hasAnyMeta || g.hasAnyMeta
  | .cPushout a b c f g => a.hasAnyMeta || b.hasAnyMeta || c.hasAnyMeta || f.hasAnyMeta || g.hasAnyMeta
  | .glueP f g c _ => f.hasAnyMeta || g.hasAnyMeta || c.hasAnyMeta
  | .lam _ A body => A.hasAnyMeta || body.hasAnyMeta
  | .plam _ body => body.hasAnyMeta
  | .papp p _ => p.hasAnyMeta
  | .split _ t _ u => t.hasAnyMeta || u.hasAnyMeta
  | .glue _ T e B => T.hasAnyMeta || e.hasAnyMeta || B.hasAnyMeta
  | .cGlue _ t e b => t.hasAnyMeta || e.hasAnyMeta || b.hasAnyMeta
  | .glueTm _ T e t B a => T.hasAnyMeta || e.hasAnyMeta || t.hasAnyMeta || B.hasAnyMeta || a.hasAnyMeta
  | .unglue _ e B g => e.hasAnyMeta || B.hasAnyMeta || g.hasAnyMeta
  | .com _ A _ _ _ _ t b => A.hasAnyMeta || t.hasAnyMeta || b.hasAnyMeta
  | .fhcom A _ _ _ _ t b => A.hasAnyMeta || t.hasAnyMeta || b.hasAnyMeta
  | .coe _ A _ _ b => A.hasAnyMeta || b.hasAnyMeta
  | .coeTrunc _ A _ _ b => A.hasAnyMeta || b.hasAnyMeta
  | .coeId _ A a0 a1 _ _ b => A.hasAnyMeta || a0.hasAnyMeta || a1.hasAnyMeta || b.hasAnyMeta
  | .coeQuot _ A _ _ R _ _ b => A.hasAnyMeta || R.hasAnyMeta || b.hasAnyMeta
  | .coePushout _ A B C f g _ _ b => A.hasAnyMeta || B.hasAnyMeta || C.hasAnyMeta || f.hasAnyMeta || g.hasAnyMeta || b.hasAnyMeta
  | .hcom A _ _ _ _ t b => A.hasAnyMeta || t.hasAnyMeta || b.hasAnyMeta
  | .emptyRec _ C u => C.hasAnyMeta || u.hasAnyMeta
  | .boolRec _ C u u0 u1 => C.hasAnyMeta || u.hasAnyMeta || u0.hasAnyMeta || u1.hasAnyMeta
  | .natRec _ C z _ _ s u => C.hasAnyMeta || z.hasAnyMeta || s.hasAnyMeta || u.hasAnyMeta
  | .sumRec _ C _ u0 _ v u => C.hasAnyMeta || u0.hasAnyMeta || v.hasAnyMeta || u.hasAnyMeta
  | .listRec _ C z _ _ _ col xs => C.hasAnyMeta || z.hasAnyMeta || col.hasAnyMeta || xs.hasAnyMeta
  | .s1Rec _ C b _ l sc => C.hasAnyMeta || b.hasAnyMeta || l.hasAnyMeta || sc.hasAnyMeta
  | .truncRec _ C _ f sq sc => C.hasAnyMeta || f.hasAnyMeta || sq.hasAnyMeta || sc.hasAnyMeta
  | .idRec _ _ C A a0 d e => C.hasAnyMeta || A.hasAnyMeta || a0.hasAnyMeta || d.hasAnyMeta || e.hasAnyMeta
  | .quotRec _ C _ f eq tr sc => C.hasAnyMeta || f.hasAnyMeta || eq.hasAnyMeta || tr.hasAnyMeta || sc.hasAnyMeta
  | .pushoutRec _ M _ fl _ fr _ _ fg sc => M.hasAnyMeta || fl.hasAnyMeta || fr.hasAnyMeta || fg.hasAnyMeta || sc.hasAnyMeta
  | .emeta _ _ _ => true
termination_by structural t

mutual
  def ETm.lsubstList (ts : List ETm) (sub : List (Name × ELvl)) : List ETm :=
    match ts with
    | [] => []
    | x :: xs => x.lsubstGo sub :: ETm.lsubstList xs sub
  termination_by structural ts

  def ETm.lsubstGo (t : ETm) (sub : List (Name × ELvl)) : ETm :=
    match t with
    | .leaf l => .leaf (l.lsubst sub)
    | .lvar idx => .lvar idx
    | .loop r => .loop r
    | .squash x y r => .squash (x.lsubstGo sub) (y.lsubstGo sub) r
    | .unOp op a => .unOp op (a.lsubstGo sub)
    | .binOp op a b => .binOp op (a.lsubstGo sub) (b.lsubstGo sub)
    | .pi m x A B => .pi m x (A.lsubstGo sub) (B.lsubstGo sub)
    | .sigma x A B => .sigma x (A.lsubstGo sub) (B.lsubstGo sub)
    | .pathP i A a0 a1 => .pathP i (A.lsubstGo sub) (a0.lsubstGo sub) (a1.lsubstGo sub)
    | .cPi x a b => .cPi x (a.lsubstGo sub) (b.lsubstGo sub)
    | .cSigma x a b => .cSigma x (a.lsubstGo sub) (b.lsubstGo sub)
    | .cPathP i a a0 a1 => .cPathP i (a.lsubstGo sub) (a0.lsubstGo sub) (a1.lsubstGo sub)
    | .id A a0 a1 => .id (A.lsubstGo sub) (a0.lsubstGo sub) (a1.lsubstGo sub)
    | .cId a a0 a1 => .cId (a.lsubstGo sub) (a0.lsubstGo sub) (a1.lsubstGo sub)
    | .idIn φ p => .idIn φ (p.lsubstGo sub)
    | .quot A x y R => .quot (A.lsubstGo sub) x y (R.lsubstGo sub)
    | .cQuot a x y r => .cQuot (a.lsubstGo sub) x y (r.lsubstGo sub)
    | .quotEq a0 a1 rel r => .quotEq (a0.lsubstGo sub) (a1.lsubstGo sub) (rel.lsubstGo sub) r
    | .quotTrunc x y p q r s => .quotTrunc (x.lsubstGo sub) (y.lsubstGo sub) (p.lsubstGo sub) (q.lsubstGo sub) r s
    | .pushout A B C f g => .pushout (A.lsubstGo sub) (B.lsubstGo sub) (C.lsubstGo sub) (f.lsubstGo sub) (g.lsubstGo sub)
    | .cPushout a b c f g => .cPushout (a.lsubstGo sub) (b.lsubstGo sub) (c.lsubstGo sub) (f.lsubstGo sub) (g.lsubstGo sub)
    | .glueP f g c r => .glueP (f.lsubstGo sub) (g.lsubstGo sub) (c.lsubstGo sub) r
    | .lam x A b => .lam x (A.lsubstGo sub) (b.lsubstGo sub)
    | .plam i b => .plam i (b.lsubstGo sub)
    | .papp p r => .papp (p.lsubstGo sub) r
    | .split φ a ψ b => .split φ (a.lsubstGo sub) ψ (b.lsubstGo sub)
    | .glue φ T e B => .glue φ (T.lsubstGo sub) (e.lsubstGo sub) (B.lsubstGo sub)
    | .cGlue φ a e b => .cGlue φ (a.lsubstGo sub) (e.lsubstGo sub) (b.lsubstGo sub)
    | .glueTm φ T e u B a =>
        .glueTm φ (T.lsubstGo sub) (e.lsubstGo sub) (u.lsubstGo sub) (B.lsubstGo sub) (a.lsubstGo sub)
    | .unglue φ e B g => .unglue φ (e.lsubstGo sub) (B.lsubstGo sub) (g.lsubstGo sub)
    | .com i A r r' φ j u b => .com i (A.lsubstGo sub) r r' φ j (u.lsubstGo sub) (b.lsubstGo sub)
    | .fhcom A r r' φ j u b => .fhcom (A.lsubstGo sub) r r' φ j (u.lsubstGo sub) (b.lsubstGo sub)
    | .coe i A r r' b => .coe i (A.lsubstGo sub) r r' (b.lsubstGo sub)
    | .coeTrunc i A r r' b => .coeTrunc i (A.lsubstGo sub) r r' (b.lsubstGo sub)
    | .coeId i A a0 a1 r r' b =>
        .coeId i (A.lsubstGo sub) (a0.lsubstGo sub) (a1.lsubstGo sub) r r' (b.lsubstGo sub)
    | .coeQuot i A x y R r r' b =>
        .coeQuot i (A.lsubstGo sub) x y (R.lsubstGo sub) r r' (b.lsubstGo sub)
    | .coePushout i A B C f g r r' b =>
        .coePushout i (A.lsubstGo sub) (B.lsubstGo sub) (C.lsubstGo sub) (f.lsubstGo sub) (g.lsubstGo sub) r r' (b.lsubstGo sub)
    | .hcom A r r' φ j u b => .hcom (A.lsubstGo sub) r r' φ j (u.lsubstGo sub) (b.lsubstGo sub)
    | .emptyRec x C u => .emptyRec x (C.lsubstGo sub) (u.lsubstGo sub)
    | .boolRec x C u u0 u1 => .boolRec x (C.lsubstGo sub) (u.lsubstGo sub) (u0.lsubstGo sub) (u1.lsubstGo sub)
    | .natRec x C z k r s u => .natRec x (C.lsubstGo sub) (z.lsubstGo sub) k r (s.lsubstGo sub) (u.lsubstGo sub)
    | .sumRec x C a u0 b v u => .sumRec x (C.lsubstGo sub) a (u0.lsubstGo sub) b (v.lsubstGo sub) (u.lsubstGo sub)
    | .listRec x C z h t' r col xs =>
        .listRec x (C.lsubstGo sub) (z.lsubstGo sub) h t' r (col.lsubstGo sub) (xs.lsubstGo sub)
    | .s1Rec x C b i l sc => .s1Rec x (C.lsubstGo sub) (b.lsubstGo sub) i (l.lsubstGo sub) (sc.lsubstGo sub)
    | .truncRec x C a f sq sc =>
        .truncRec x (C.lsubstGo sub) a (f.lsubstGo sub) (sq.lsubstGo sub) (sc.lsubstGo sub)
    | .idRec y p C A a0 d e =>
        .idRec y p (C.lsubstGo sub) (A.lsubstGo sub) (a0.lsubstGo sub) (d.lsubstGo sub) (e.lsubstGo sub)
    | .quotRec x C a f eq tr sc =>
        .quotRec x (C.lsubstGo sub) a (f.lsubstGo sub) (eq.lsubstGo sub) (tr.lsubstGo sub) (sc.lsubstGo sub)
    | .pushoutRec x M a fl b fr cp i fg sc =>
        .pushoutRec x (M.lsubstGo sub) a (fl.lsubstGo sub) b (fr.lsubstGo sub) cp i (fg.lsubstGo sub) (sc.lsubstGo sub)
    | .emeta mid ds ts => .emeta mid ds (ETm.lsubstList ts sub)
  termination_by structural t
end

/-- Substitute declaration universe level parameters across an `ETm`. -/
def ETm.lsubst (t : ETm) (sub : List (Name × ELvl)) : ETm :=
  if sub.isEmpty then t else t.lsubstGo sub

mutual
  def ETm.anyLeafList (p : ELeaf → Bool) (ts : List ETm) : Bool :=
    match ts with
    | [] => false
    | x :: xs => x.anyLeaf p || ETm.anyLeafList p xs
  termination_by structural ts

  /-- Whether `p` holds of some leaf of `t`. -/
  def ETm.anyLeaf (p : ELeaf → Bool) (t : ETm) : Bool :=
    match t with
    | .leaf l => p l
    | .unOp _ a => a.anyLeaf p
    | .binOp _ a b => a.anyLeaf p || b.anyLeaf p
    | .lvar _ => false
    | .loop _ => false
    | .squash x y _ => x.anyLeaf p || y.anyLeaf p
    | .pi _ _ A B => A.anyLeaf p || B.anyLeaf p
    | .sigma _ A B => A.anyLeaf p || B.anyLeaf p
    | .pathP _ A a0 a1 => A.anyLeaf p || a0.anyLeaf p || a1.anyLeaf p
    | .cPi _ a b => a.anyLeaf p || b.anyLeaf p
    | .cSigma _ a b => a.anyLeaf p || b.anyLeaf p
    | .cPathP _ a a0 a1 => a.anyLeaf p || a0.anyLeaf p || a1.anyLeaf p
    | .id A a0 a1 => A.anyLeaf p || a0.anyLeaf p || a1.anyLeaf p
    | .cId a a0 a1 => a.anyLeaf p || a0.anyLeaf p || a1.anyLeaf p
    | .idIn _ a => a.anyLeaf p
    | .quot A _ _ R => A.anyLeaf p || R.anyLeaf p
    | .cQuot a _ _ r => a.anyLeaf p || r.anyLeaf p
    | .quotEq a0 a1 rel _ => a0.anyLeaf p || a1.anyLeaf p || rel.anyLeaf p
    | .quotTrunc x y a b _ _ => x.anyLeaf p || y.anyLeaf p || a.anyLeaf p || b.anyLeaf p
    | .pushout A B C f g => A.anyLeaf p || B.anyLeaf p || C.anyLeaf p || f.anyLeaf p || g.anyLeaf p
    | .cPushout a b c f g => a.anyLeaf p || b.anyLeaf p || c.anyLeaf p || f.anyLeaf p || g.anyLeaf p
    | .glueP f g c _ => f.anyLeaf p || g.anyLeaf p || c.anyLeaf p
    | .lam _ A body => A.anyLeaf p || body.anyLeaf p
    | .plam _ body => body.anyLeaf p
    | .papp a _ => a.anyLeaf p
    | .split _ t _ u => t.anyLeaf p || u.anyLeaf p
    | .glue _ T e B => T.anyLeaf p || e.anyLeaf p || B.anyLeaf p
    | .cGlue _ t e b => t.anyLeaf p || e.anyLeaf p || b.anyLeaf p
    | .glueTm _ T e t B a => T.anyLeaf p || e.anyLeaf p || t.anyLeaf p || B.anyLeaf p || a.anyLeaf p
    | .unglue _ e B g => e.anyLeaf p || B.anyLeaf p || g.anyLeaf p
    | .com _ A _ _ _ _ t b => A.anyLeaf p || t.anyLeaf p || b.anyLeaf p
    | .fhcom A _ _ _ _ t b => A.anyLeaf p || t.anyLeaf p || b.anyLeaf p
    | .coe _ A _ _ b => A.anyLeaf p || b.anyLeaf p
    | .coeTrunc _ A _ _ b => A.anyLeaf p || b.anyLeaf p
    | .coeId _ A a0 a1 _ _ b => A.anyLeaf p || a0.anyLeaf p || a1.anyLeaf p || b.anyLeaf p
    | .coeQuot _ A _ _ R _ _ b => A.anyLeaf p || R.anyLeaf p || b.anyLeaf p
    | .coePushout _ A B C f g _ _ b => A.anyLeaf p || B.anyLeaf p || C.anyLeaf p || f.anyLeaf p || g.anyLeaf p || b.anyLeaf p
    | .hcom A _ _ _ _ t b => A.anyLeaf p || t.anyLeaf p || b.anyLeaf p
    | .emptyRec _ C u => C.anyLeaf p || u.anyLeaf p
    | .boolRec _ C u u0 u1 => C.anyLeaf p || u.anyLeaf p || u0.anyLeaf p || u1.anyLeaf p
    | .natRec _ C z _ _ s u => C.anyLeaf p || z.anyLeaf p || s.anyLeaf p || u.anyLeaf p
    | .sumRec _ C _ u0 _ v u => C.anyLeaf p || u0.anyLeaf p || v.anyLeaf p || u.anyLeaf p
    | .listRec _ C z _ _ _ col xs => C.anyLeaf p || z.anyLeaf p || col.anyLeaf p || xs.anyLeaf p
    | .s1Rec _ C b _ l sc => C.anyLeaf p || b.anyLeaf p || l.anyLeaf p || sc.anyLeaf p
    | .truncRec _ C _ f sq sc => C.anyLeaf p || f.anyLeaf p || sq.anyLeaf p || sc.anyLeaf p
    | .idRec _ _ C A a0 d e => C.anyLeaf p || A.anyLeaf p || a0.anyLeaf p || d.anyLeaf p || e.anyLeaf p
    | .quotRec _ C _ f eq tr sc => C.anyLeaf p || f.anyLeaf p || eq.anyLeaf p || tr.anyLeaf p || sc.anyLeaf p
    | .pushoutRec _ M _ fl _ fr _ _ fg sc => M.anyLeaf p || fl.anyLeaf p || fr.anyLeaf p || fg.anyLeaf p || sc.anyLeaf p
    | .emeta _ _ ts => ETm.anyLeafList p ts
  termination_by structural t
end

/-- Check whether `t` contains any unsolved `ELvl.lmeta`. -/
def ETm.hasAnyLvlMeta (t : ETm) : Bool := t.anyLeaf (·.hasAnyLvlMeta)

/-- Substitute `inTrunc (lvar 0)` into motive `C` (matching `TSub.inTruncSub` in core syntax). -/
def eInTruncSub (C : ETm) : ETm :=
  (C.tshift 1 1).tsubst1 0 (.unOp .inTrunc (.lvar 0))

/-- Substitute `quotIn (lvar 0)` into motive `C` (matching `TSub.quotInSub` in core syntax). -/
def eQuotInSub (C : ETm) : ETm :=
  (C.tshift 1 1).tsubst1 0 (.unOp .quotIn (.lvar 0))

/-- Substitute `inlP (lvar 0)` into motive `M` (matching `TSub.inlPSub` in core syntax). -/
def eInlPSub (M : ETm) : ETm :=
  (M.tshift 1 1).tsubst1 0 (.unOp .inlP (.lvar 0))

/-- Substitute `inrP (lvar 0)` into motive `M` (matching `TSub.inrPSub` in core syntax). -/
def eInrPSub (M : ETm) : ETm :=
  (M.tshift 1 1).tsubst1 0 (.unOp .inrP (.lvar 0))

/-- Substitute `glueP f g (lvar 0) (var 0)` into motive `M` (matching `TSub.gluePSub` in core syntax). -/
def eGluePSub (f g M : ETm) : ETm :=
  ((M.dshift 0 1).tshift 1 1).tsubst1 0
    (.glueP ((f.dshift 0 1).tshift 0 1) ((g.dshift 0 1).tshift 0 1) (.lvar 0) (.var 0))

/-- Reflexivity abbreviation `reflId a0 := idIn [0 = 0] (<_> a0)` in `ETm`. -/
def eReflId (a0 : ETm) : ETm :=
  .idIn (.eq .zero .zero) (.plam ['_'] (a0.dshift 0 1))

/-- Capture-avoiding simultaneous substitution of `(u1, u0)` for de Bruijn variables `(1, 0)` in `C`. -/
def ETm.tsubst2 (C u1 u0 : ETm) : ETm :=
  (C.tsubst1 0 (u0.tshift 0 1)).tsubst1 0 u1

/-- Derived `truncSqTy A C` in `ETm` matching `Feijoa.Syntax.truncSqTy` exactly:
    `Π (x : Trunc A) (y : Trunc A) (u : C[x]) (v : C[y]). PathP (i. C[squash x y i]) u v`. -/
def eTruncSqTy (A C : ETm) : ETm :=
  let tA0 := ETm.unOp .trunc A
  let tA1 := ETm.unOp .trunc (A.tshift 0 1)
  let Cx := C.tshift 0 1
  let Cy := (C.tshift 1 1).tshift 0 1
  let Csq := ((C.dshift 0 1).tshift 1 4).tsubst1 0 (.squash (.lvar 3) (.lvar 2) (.var 0))
  .pi .explicit ['_', 'x'] tA0
    (.pi .explicit ['_', 'y'] tA1
      (.pi .explicit ['_', 'u'] Cx
        (.pi .explicit ['_', 'v'] Cy
          (.pathP ['_', 'i'] Csq (.lvar 1) (.lvar 0)))))

/-- Derived `quotEqTy A R C f` in `ETm` matching `Feijoa.Syntax.quotEqTy` exactly:
    `Π (a0 : A) (a1 : A) (rel : R[a0, a1]). PathP (i. C[quotEq a0 a1 rel i]) (f[a0]) (f[a1])`. -/
def eQuotEqTy (A R C f : ETm) : ETm :=
  let Ceq := ((C.dshift 0 1).tshift 1 3).tsubst1 0 (.quotEq (.lvar 2) (.lvar 1) (.lvar 0) (.var 0))
  let fa0 := (f.tshift 1 3).tsubst1 0 (.lvar 2)
  let fa1 := (f.tshift 1 3).tsubst1 0 (.lvar 1)
  .pi .explicit ['_', 'a', '0'] A
    (.pi .explicit ['_', 'a', '1'] (A.tshift 0 1)
      (.pi .explicit ['_', 'r', 'e', 'l'] R
        (.pathP ['_', 'i'] Ceq fa0 fa1)))

/-- Derived `quotSetTy A R C` in `ETm` matching `Feijoa.Syntax.quotSetTy` exactly:
    `Π (x y : Q) (p q : PathP (_. Q) x y) (u : C[x]) (v : C[y])
       (hp : PathP (j. C[p @ j]) u v) (hq : PathP (j. C[q @ j]) u v).
       PathP (i. PathP (j. C[quotTrunc x y p q i j]) u v) hp hq`. -/
def eQuotSetTy (A R C : ETm) : ETm :=
  let Q : ETm := .quot A ['_', 'x'] ['_', 'y'] R
  let Q1 := Q.tshift 0 1
  let Q2d := (Q.dshift 0 1).tshift 0 2
  let Q3d := (Q.dshift 0 1).tshift 0 3
  let Cx := (C.tshift 1 4).tsubst1 0 (.lvar 3)
  let Cy := (C.tshift 1 5).tsubst1 0 (.lvar 3)
  let Cp := ((C.dshift 0 1).tshift 1 6).tsubst1 0 (.papp (.lvar 3) (.var 0))
  let Cq := ((C.dshift 0 1).tshift 1 7).tsubst1 0 (.papp (.lvar 3) (.var 0))
  let Ctr := ((C.dshift 0 2).tshift 1 8).tsubst1 0
    (.quotTrunc (.lvar 7) (.lvar 6) (.lvar 5) (.lvar 4) (.var 1) (.var 0))
  .pi .explicit ['_', 'x'] Q
    (.pi .explicit ['_', 'y'] Q1
      (.pi .explicit ['_', 'p'] (.pathP ['_'] Q2d (.lvar 1) (.lvar 0))
        (.pi .explicit ['_', 'q'] (.pathP ['_'] Q3d (.lvar 2) (.lvar 1))
          (.pi .explicit ['_', 'u'] Cx
            (.pi .explicit ['_', 'v'] Cy
              (.pi .explicit ['_', 'h', 'p'] (.pathP ['_', 'j'] Cp (.lvar 1) (.lvar 0))
                (.pi .explicit ['_', 'h', 'q'] (.pathP ['_', 'j'] Cq (.lvar 2) (.lvar 1))
                  (.pathP ['_', 'i']
                    (.pathP ['_', 'j'] Ctr (.lvar 3) (.lvar 2))
                    (.lvar 1) (.lvar 0)))))))))

/-- Contractible-fiber `Equiv A B` type matching `Feijoa.Syntax.equivTy` exactly. -/
def mkEquivTy (A B : ETm) : ETm :=
  let hfiber (A' B' fn b : ETm) : ETm :=
    .sigma ['x'] A'
      (.pathP ['_'] ((B'.dshift 0 1).tshift 0 1) (.binOp .app (fn.tshift 0 1) (.lvar 0)) (b.tshift 0 1))
  let isContr (C : ETm) : ETm :=
    .sigma ['c'] C
      (.pi .explicit ['w'] (C.tshift 0 1)
        (.pathP ['_'] (((C.dshift 0 1).tshift 0 1).tshift 0 1) (.lvar 1) (.lvar 0)))
  let isEquiv (A' B' fn : ETm) : ETm :=
    .pi .explicit ['y'] B' (isContr (hfiber (A'.tshift 0 1) (B'.tshift 0 1) (fn.tshift 0 1) (.lvar 0)))
  .sigma ['f'] (.pi .explicit ['x'] A (B.tshift 0 1)) (isEquiv (A.tshift 0 1) (B.tshift 0 1) (.lvar 0))


/-! ## A `let` whose arguments are not all known -/

/-- The name of the unused binder in the type of a `let` that `openLet` keeps. No source file can write it.
    `annotated` is whether the `let` had a type in the text. -/
def openLetName (annotated : Bool) : Name :=
  if annotated then ['_', 'l', 'e', 't', ':', '?'] else ['_', 'l', 'e', 't', '?']

/-- `let x : A := v in b` for a body `b` that still has metavariables, as a marked β-redex (issue #721).
    Every metavariable has the variables in scope as arguments. Putting `v` in the place of `x` would copy it
    into each of them, and with `m` metavariables in each value a chain of `n` `let`s would grow like
    `(m + 1) ^ n`. When they are solved, those arguments are gone, and `ETm.closeLets` does the
    replacement. Evaluation reads the redex as it stands. -/
def openLet (annotated : Bool) (x : Name) (A v b T : ETm) : ETm :=
  .binOp .app (.binOp .ann (.lam x A b) (.pi .explicit (openLetName annotated) A T)) v

/-- `.binOp op f v`, or what it stands for if it is a `let` that `openLet` kept. -/
def closeLet (op : EBinOp) (f v : ETm) : ETm :=
  match op, f with
  | .app, .binOp .ann (.lam _ A b) (.pi _ nm _ _) =>
      if nameEq nm (openLetName true) then b.tsubst1 0 (.binOp .ann v A)
      else if nameEq nm (openLetName false) then b.tsubst1 0 v
      else .binOp op f v
  | _, _ => .binOp op f v

mutual
  def ETm.closeLetsList (es : List ETm) : List ETm :=
    match es with
    | [] => []
    | x :: xs => x.closeLets :: ETm.closeLetsList xs
  termination_by structural es

  /-- `t` with each `let` that `openLet` kept replaced by its body, with the value in place of the variable. -/
  def ETm.closeLets (t : ETm) : ETm :=
    match t with
    | .leaf l => .leaf l
    | .unOp op a => .unOp op a.closeLets
    | .binOp op a b => closeLet op a.closeLets b.closeLets
    | .lvar idx => .lvar idx
    | .loop r => .loop r
    | .squash x y r => .squash x.closeLets y.closeLets r
    | .pi m x A B => .pi m x A.closeLets B.closeLets
    | .sigma x A B => .sigma x A.closeLets B.closeLets
    | .pathP i A a0 a1 => .pathP i A.closeLets a0.closeLets a1.closeLets
    | .cPi x a b => .cPi x a.closeLets b.closeLets
    | .cSigma x a b => .cSigma x a.closeLets b.closeLets
    | .cPathP i a a0 a1 => .cPathP i a.closeLets a0.closeLets a1.closeLets
    | .id A a0 a1 => .id A.closeLets a0.closeLets a1.closeLets
    | .cId a a0 a1 => .cId a.closeLets a0.closeLets a1.closeLets
    | .idIn φ p => .idIn φ p.closeLets
    | .quot A x y R => .quot A.closeLets x y R.closeLets
    | .cQuot a x y r => .cQuot a.closeLets x y r.closeLets
    | .quotEq a0 a1 rel r => .quotEq a0.closeLets a1.closeLets rel.closeLets r
    | .quotTrunc x y p q r s => .quotTrunc x.closeLets y.closeLets p.closeLets q.closeLets r s
    | .pushout A B C f g =>
        .pushout A.closeLets B.closeLets C.closeLets f.closeLets g.closeLets
    | .cPushout a b cp f g =>
        .cPushout a.closeLets b.closeLets cp.closeLets f.closeLets g.closeLets
    | .glueP f g cp r => .glueP f.closeLets g.closeLets cp.closeLets r
    | .lam x A b => .lam x A.closeLets b.closeLets
    | .plam i b => .plam i b.closeLets
    | .papp p r => .papp p.closeLets r
    | .split φ a ψ b => .split φ a.closeLets ψ b.closeLets
    | .glue φ T e B => .glue φ T.closeLets e.closeLets B.closeLets
    | .cGlue φ a e b => .cGlue φ a.closeLets e.closeLets b.closeLets
    | .glueTm φ T e u B a => .glueTm φ T.closeLets e.closeLets u.closeLets B.closeLets a.closeLets
    | .unglue φ e B g => .unglue φ e.closeLets B.closeLets g.closeLets
    | .com i A r r' φ j u b => .com i A.closeLets r r' φ j u.closeLets b.closeLets
    | .fhcom A r r' φ j u b => .fhcom A.closeLets r r' φ j u.closeLets b.closeLets
    | .coe i A r r' b => .coe i A.closeLets r r' b.closeLets
    | .coeTrunc i A r r' b => .coeTrunc i A.closeLets r r' b.closeLets
    | .coeId i A a0 a1 r r' b =>
        .coeId i A.closeLets a0.closeLets a1.closeLets r r' b.closeLets
    | .coeQuot i A x y R r r' b =>
        .coeQuot i A.closeLets x y R.closeLets r r' b.closeLets
    | .coePushout i A B C f g r r' b =>
        .coePushout i A.closeLets B.closeLets C.closeLets
          f.closeLets g.closeLets r r' b.closeLets
    | .hcom A r r' φ j u b => .hcom A.closeLets r r' φ j u.closeLets b.closeLets
    | .emptyRec x C u => .emptyRec x C.closeLets u.closeLets
    | .boolRec x C u u0 u1 => .boolRec x C.closeLets u.closeLets u0.closeLets u1.closeLets
    | .natRec x C z k' r s u => .natRec x C.closeLets z.closeLets k' r s.closeLets u.closeLets
    | .sumRec x C a u0 b v u =>
        .sumRec x C.closeLets a u0.closeLets b v.closeLets u.closeLets
    | .listRec x C z h t' r col xs =>
        .listRec x C.closeLets z.closeLets h t' r col.closeLets xs.closeLets
    | .s1Rec x C b i l sc => .s1Rec x C.closeLets b.closeLets i l.closeLets sc.closeLets
    | .truncRec x C a f sq sc =>
        .truncRec x C.closeLets a f.closeLets sq.closeLets sc.closeLets
    | .idRec y p C A a0 d e =>
        .idRec y p C.closeLets A.closeLets a0.closeLets d.closeLets e.closeLets
    | .quotRec x C a f eq tr sc =>
        .quotRec x C.closeLets a f.closeLets eq.closeLets tr.closeLets sc.closeLets
    | .pushoutRec x M a fl b fr cp i fg sc =>
        .pushoutRec x M.closeLets a fl.closeLets b fr.closeLets
          cp i fg.closeLets sc.closeLets
    | .emeta mid ds ts => .emeta mid ds (ETm.closeLetsList ts)

  termination_by structural t
end

end Feijoa.Frontend.Surface
