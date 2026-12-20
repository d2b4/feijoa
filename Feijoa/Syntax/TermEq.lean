module

public import Feijoa.Syntax.FastSubst.Defs

@[expose] public section

/-!
# Structural equality (`Feijoa.Syntax.TermEq`, issue #124)

`{Lvl,Cof,Ty,Tm}.beqFast` decide syntactic equality of levels, cofibrations, types and terms. The
extraction reducer's `unglue` check and the kernel's `tyDown0` compare with them in place of the
derived `DecidableEq` instances, whose `decide` the `Whnf` and `ExtractReduce` cost ratchets forbid.

Each function dispatches on its first argument and then matches the second (a 1-level outer
dispatch, AGENTS.md preference 8), and it compares a node's constant-time fields (operators,
dimensions, indices) before its subterms, stopping at the first difference. Each `_eq` theorem
shows that it is `decide (a = b)`.
-/

namespace Feijoa.Syntax

/-- Constant-time `Bool` equality on `TyUnOp`. -/
def TyUnOp.beq : TyUnOp → TyUnOp → Bool
  | .list, .list => true
  | .susp, .susp => true
  | .trunc, .trunc => true
  | _, _ => false

theorem TyUnOp.beq_eq_decide (a b : TyUnOp) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Constant-time `Bool` equality on `BinderKind`. -/
def BinderKind.beq : BinderKind → BinderKind → Bool
  | .pi, .pi => true
  | .sigma, .sigma => true
  | _, _ => false

theorem BinderKind.beq_eq_decide (a b : BinderKind) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Constant-time `Bool` equality on `TmUnOp`. -/
def TmUnOp.beq : TmUnOp → TmUnOp → Bool
  | .succ, .succ => true
  | .inl, .inl => true
  | .inr, .inr => true
  | .fst, .fst => true
  | .snd, .snd => true
  | .lift, .lift => true
  | .cList, .cList => true
  | .cSusp, .cSusp => true
  | .inTrunc, .inTrunc => true
  | .cTrunc, .cTrunc => true
  | .quotIn, .quotIn => true
  | .inlP, .inlP => true
  | .inrP, .inrP => true
  | _, _ => false

theorem TmUnOp.beq_eq_decide (a b : TmUnOp) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Constant-time `Bool` equality on `TmBinOp`. -/
def TmBinOp.beq : TmBinOp → TmBinOp → Bool
  | .app, .app => true
  | .pair, .pair => true
  | .cSum, .cSum => true
  | .cons, .cons => true
  | _, _ => false

theorem TmBinOp.beq_eq_decide (a b : TmBinOp) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Constant-time `Bool` equality on `TmDim1Op`. -/
def TmDim1Op.beq : TmDim1Op → TmDim1Op → Bool
  | .papp, .papp => true
  | .merid, .merid => true
  | _, _ => false

theorem TmDim1Op.beq_eq_decide (a b : TmDim1Op) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Constant-time `Bool` equality on `TmTriDim1Op`. -/
def TmTriDim1Op.beq : TmTriDim1Op → TmTriDim1Op → Bool
  | .quotEq, .quotEq => true
  | .glueP, .glueP => true
  | _, _ => false

theorem TmTriDim1Op.beq_eq_decide (a b : TmTriDim1Op) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- `decide (a = b)` on levels, stopping at the first difference. -/
def Lvl.beqFast : Lvl → Lvl → Bool
  | .zero, other =>
      match other with | .zero => Bool.true | _ => Bool.false
  | .succ a, other =>
      match other with | .succ b => a.beqFast b | _ => Bool.false
  | .lmax a1 a2, other =>
      match other with
      | .lmax b1 b2 =>
          match a1.beqFast b1 with
          | Bool.false => Bool.false
          | Bool.true => a2.beqFast b2
      | _ => Bool.false
  | .lvar i, other =>
      match other with
      | .lvar j => if i = j then Bool.true else Bool.false
      | _ => Bool.false

/-- `decide (us = vs)` on level lists. -/
def Lvl.listBeqFast : List Lvl → List Lvl → Bool
  | [], other =>
      match other with | [] => Bool.true | _ => Bool.false
  | l :: us, other =>
      match other with
      | l' :: vs =>
          match l.beqFast l' with
          | Bool.false => Bool.false
          | Bool.true => Lvl.listBeqFast us vs
      | [] => Bool.false

/-- `decide (a = b)` on cofibrations, stopping at the first difference. -/
def Cof.beqFast {d : Nat} : Cof d → Cof d → Bool
  | .ceq r s, other =>
      match other with
      | .ceq r' s' =>
          match Dim.beq r r' with
          | Bool.false => Bool.false
          | Bool.true => Dim.beq s s'
      | _ => Bool.false
  | .cor a b, other =>
      match other with
      | .cor a' b' =>
          match a.beqFast a' with
          | Bool.false => Bool.false
          | Bool.true => b.beqFast b'
      | _ => Bool.false
  | .cand a b, other =>
      match other with
      | .cand a' b' =>
          match a.beqFast a' with
          | Bool.false => Bool.false
          | Bool.true => b.beqFast b'
      | _ => Bool.false
  | .call a, other =>
      match other with | .call a' => a.beqFast a' | _ => Bool.false

/-- `decide (a = b)` on type leaves. -/
def TyLeaf.beqFast :
    TyLeaf → TyLeaf → Bool
  | .empty, other => match other with | .empty => Bool.true | _ => Bool.false
  | .unit, other => match other with | .unit => Bool.true | _ => Bool.false
  | .bool, other => match other with | .bool => Bool.true | _ => Bool.false
  | .nat, other => match other with | .nat => Bool.true | _ => Bool.false
  | .s1, other => match other with | .s1 => Bool.true | _ => Bool.false
  | .u l, other => match other with | .u l' => l.beqFast l' | _ => Bool.false

/-- `decide (a = b)` on term leaves. -/
def TmLeaf.beqFast :
    TmLeaf → TmLeaf → Bool
  | .tt, other => match other with | .tt => Bool.true | _ => Bool.false
  | .true, other => match other with | .true => Bool.true | _ => Bool.false
  | .false, other => match other with | .false => Bool.true | _ => Bool.false
  | .zero, other => match other with | .zero => Bool.true | _ => Bool.false
  | .abort, other => match other with | .abort => Bool.true | _ => Bool.false
  | .nil, other => match other with | .nil => Bool.true | _ => Bool.false
  | .base, other => match other with | .base => Bool.true | _ => Bool.false
  | .north, other => match other with | .north => Bool.true | _ => Bool.false
  | .south, other => match other with | .south => Bool.true | _ => Bool.false
  | .natLit k, other =>
      match other with
      | .natLit k' => if k = k' then Bool.true else Bool.false
      | _ => Bool.false
  | .cEmpty l, other => match other with | .cEmpty l' => l.beqFast l' | _ => Bool.false
  | .cUnit l, other => match other with | .cUnit l' => l.beqFast l' | _ => Bool.false
  | .cBool l, other => match other with | .cBool l' => l.beqFast l' | _ => Bool.false
  | .cNat l, other => match other with | .cNat l' => l.beqFast l' | _ => Bool.false
  | .cS1 l, other => match other with | .cS1 l' => l.beqFast l' | _ => Bool.false
  | .cU l j, other =>
      match other with
      | .cU l' j' =>
          match l.beqFast l' with
          | Bool.false => Bool.false
          | Bool.true => j.beqFast j'
      | _ => Bool.false

mutual
  /-- `decide (A = B)` on types: it compares a node's constant-time fields before its subterms and
      stops at the first difference. -/
  def Ty.beqFast {d n : Nat} :
      Ty d n → Ty d n → Bool
    | .leaf k, other =>
        match other with
        | .leaf k' =>
            k.beqFast k'
        | _ => Bool.false
    | .unOp op A, other =>
        match other with
        | .unOp op' A' =>
            match op.beq op' with
            | Bool.false => Bool.false
            | Bool.true =>
                A.beqFast A'
        | _ => Bool.false
    | .sum A B, other =>
        match other with
        | .sum A' B' =>
            match A.beqFast A' with
            | Bool.false => Bool.false
            | Bool.true =>
                B.beqFast B'
        | _ => Bool.false
    | .binder op A B, other =>
        match other with
        | .binder op' A' B' =>
            match op.beq op' with
            | Bool.false => Bool.false
            | Bool.true =>
                match A.beqFast A' with
                | Bool.false => Bool.false
                | Bool.true =>
                    B.beqFast B'
        | _ => Bool.false
    | .pathP A a0 a1, other =>
        match other with
        | .pathP A' a0' a1' =>
            match A.beqFast A' with
            | Bool.false => Bool.false
            | Bool.true =>
                match a0.beqFast a0' with
                | Bool.false => Bool.false
                | Bool.true =>
                    a1.beqFast a1'
        | _ => Bool.false
    | .el a, other =>
        match other with
        | .el a' =>
            a.beqFast a'
        | _ => Bool.false
    | .glue φ T e B, other =>
        match other with
        | .glue φ' T' e' B' =>
            match φ.beqFast φ' with
            | Bool.false => Bool.false
            | Bool.true =>
                match T.beqFast T' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match e.beqFast e' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        B.beqFast B'
        | _ => Bool.false
    | .id A a0 a1, other =>
        match other with
        | .id A' a0' a1' =>
            match A.beqFast A' with
            | Bool.false => Bool.false
            | Bool.true =>
                match a0.beqFast a0' with
                | Bool.false => Bool.false
                | Bool.true =>
                    a1.beqFast a1'
        | _ => Bool.false
    | .quot A R, other =>
        match other with
        | .quot A' R' =>
            match A.beqFast A' with
            | Bool.false => Bool.false
            | Bool.true =>
                R.beqFast R'
        | _ => Bool.false
    | .pushout A B C f g, other =>
        match other with
        | .pushout A' B' C' f' g' =>
            match A.beqFast A' with
            | Bool.false => Bool.false
            | Bool.true =>
                match B.beqFast B' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match C.beqFast C' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        match f.beqFast f' with
                        | Bool.false => Bool.false
                        | Bool.true =>
                            g.beqFast g'
        | _ => Bool.false

  /-- `decide (a = b)` on terms; see `Ty.beqFast`. -/
  def Tm.beqFast {d n : Nat} :
      Tm d n → Tm d n → Bool
    | .var x, other =>
        match other with
        | .var x' =>
            if x.val = x'.val then
              Bool.true
            else Bool.false
        | _ => Bool.false
    | .const c us, other =>
        match other with
        | .const c' us' =>
            if c = c' then
              Lvl.listBeqFast us us'
            else Bool.false
        | _ => Bool.false
    | .leaf k, other =>
        match other with
        | .leaf k' =>
            k.beqFast k'
        | _ => Bool.false
    | .unOp op t, other =>
        match other with
        | .unOp op' t' =>
            match op.beq op' with
            | Bool.false => Bool.false
            | Bool.true =>
                t.beqFast t'
        | _ => Bool.false
    | .binOp op a b, other =>
        match other with
        | .binOp op' a' b' =>
            match op.beq op' with
            | Bool.false => Bool.false
            | Bool.true =>
                match a.beqFast a' with
                | Bool.false => Bool.false
                | Bool.true =>
                    b.beqFast b'
        | _ => Bool.false
    | .cBinder op a b, other =>
        match other with
        | .cBinder op' a' b' =>
            match op.beq op' with
            | Bool.false => Bool.false
            | Bool.true =>
                match a.beqFast a' with
                | Bool.false => Bool.false
                | Bool.true =>
                    b.beqFast b'
        | _ => Bool.false
    | .dim1 op t r, other =>
        match other with
        | .dim1 op' t' r' =>
            match op.beq op' with
            | Bool.false => Bool.false
            | Bool.true =>
                match Dim.beq r r' with
                | Bool.false => Bool.false
                | Bool.true =>
                    t.beqFast t'
        | _ => Bool.false
    | .triDim1 op a b c r, other =>
        match other with
        | .triDim1 op' a' b' c' r' =>
            match op.beq op' with
            | Bool.false => Bool.false
            | Bool.true =>
                match Dim.beq r r' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match a.beqFast a' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        match b.beqFast b' with
                        | Bool.false => Bool.false
                        | Bool.true =>
                            c.beqFast c'
        | _ => Bool.false
    | .coeHit A r r2 b, other =>
        match other with
        | .coeHit A' r' r2' b' =>
            match Dim.beq r r' with
            | Bool.false => Bool.false
            | Bool.true =>
                match Dim.beq r2 r2' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match A.beqFast A' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        b.beqFast b'
        | _ => Bool.false
    | .emptyRec C t, other =>
        match other with
        | .emptyRec C' t' =>
            match C.beqFast C' with
            | Bool.false => Bool.false
            | Bool.true =>
                t.beqFast t'
        | _ => Bool.false
    | .boolRec C t u0 u1, other =>
        match other with
        | .boolRec C' t' u0' u1' =>
            match C.beqFast C' with
            | Bool.false => Bool.false
            | Bool.true =>
                match t.beqFast t' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match u0.beqFast u0' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        u1.beqFast u1'
        | _ => Bool.false
    | .natRec C z s t, other =>
        match other with
        | .natRec C' z' s' t' =>
            match C.beqFast C' with
            | Bool.false => Bool.false
            | Bool.true =>
                match z.beqFast z' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match s.beqFast s' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        t.beqFast t'
        | _ => Bool.false
    | .sumRec C u v t, other =>
        match other with
        | .sumRec C' u' v' t' =>
            match C.beqFast C' with
            | Bool.false => Bool.false
            | Bool.true =>
                match u.beqFast u' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match v.beqFast v' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        t.beqFast t'
        | _ => Bool.false
    | .lam A t, other =>
        match other with
        | .lam A' t' =>
            match A.beqFast A' with
            | Bool.false => Bool.false
            | Bool.true =>
                t.beqFast t'
        | _ => Bool.false
    | .plam t, other =>
        match other with
        | .plam t' =>
            t.beqFast t'
        | _ => Bool.false
    | .split φ t ψ u, other =>
        match other with
        | .split φ' t' ψ' u' =>
            match φ.beqFast φ' with
            | Bool.false => Bool.false
            | Bool.true =>
                match t.beqFast t' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match ψ.beqFast ψ' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        u.beqFast u'
        | _ => Bool.false
    | .com A r r2 φ t b, other =>
        match other with
        | .com A' r' r2' φ' t' b' =>
            match Dim.beq r r' with
            | Bool.false => Bool.false
            | Bool.true =>
                match Dim.beq r2 r2' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match A.beqFast A' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        match φ.beqFast φ' with
                        | Bool.false => Bool.false
                        | Bool.true =>
                            match t.beqFast t' with
                            | Bool.false => Bool.false
                            | Bool.true =>
                                b.beqFast b'
        | _ => Bool.false
    | .fhcom A r r2 φ t b, other =>
        match other with
        | .fhcom A' r' r2' φ' t' b' =>
            match Dim.beq r r' with
            | Bool.false => Bool.false
            | Bool.true =>
                match Dim.beq r2 r2' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match A.beqFast A' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        match φ.beqFast φ' with
                        | Bool.false => Bool.false
                        | Bool.true =>
                            match t.beqFast t' with
                            | Bool.false => Bool.false
                            | Bool.true =>
                                b.beqFast b'
        | _ => Bool.false
    | .ann t A, other =>
        match other with
        | .ann t' A' =>
            match t.beqFast t' with
            | Bool.false => Bool.false
            | Bool.true =>
                A.beqFast A'
        | _ => Bool.false
    | .cPathP a a0 a1, other =>
        match other with
        | .cPathP a' a0' a1' =>
            match a.beqFast a' with
            | Bool.false => Bool.false
            | Bool.true =>
                match a0.beqFast a0' with
                | Bool.false => Bool.false
                | Bool.true =>
                    a1.beqFast a1'
        | _ => Bool.false
    | .cGlue φ t e b, other =>
        match other with
        | .cGlue φ' t' e' b' =>
            match φ.beqFast φ' with
            | Bool.false => Bool.false
            | Bool.true =>
                match t.beqFast t' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match e.beqFast e' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        b.beqFast b'
        | _ => Bool.false
    | .glueTm φ T e B t a, other =>
        match other with
        | .glueTm φ' T' e' B' t' a' =>
            match φ.beqFast φ' with
            | Bool.false => Bool.false
            | Bool.true =>
                match T.beqFast T' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match e.beqFast e' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        match B.beqFast B' with
                        | Bool.false => Bool.false
                        | Bool.true =>
                            match t.beqFast t' with
                            | Bool.false => Bool.false
                            | Bool.true =>
                                a.beqFast a'
        | _ => Bool.false
    | .unglue φ e B g, other =>
        match other with
        | .unglue φ' e' B' g' =>
            match φ.beqFast φ' with
            | Bool.false => Bool.false
            | Bool.true =>
                match e.beqFast e' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match B.beqFast B' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        g.beqFast g'
        | _ => Bool.false
    | .listRec C z c xs, other =>
        match other with
        | .listRec C' z' c' xs' =>
            match C.beqFast C' with
            | Bool.false => Bool.false
            | Bool.true =>
                match z.beqFast z' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match c.beqFast c' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        xs.beqFast xs'
        | _ => Bool.false
    | .loop r, other =>
        match other with
        | .loop r' =>
            match Dim.beq r r' with
            | Bool.false => Bool.false
            | Bool.true =>
                Bool.true
        | _ => Bool.false
    | .s1Rec C b l x, other =>
        match other with
        | .s1Rec C' b' l' x' =>
            match C.beqFast C' with
            | Bool.false => Bool.false
            | Bool.true =>
                match b.beqFast b' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match l.beqFast l' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        x.beqFast x'
        | _ => Bool.false
    | .suspRec C nT sT mt x, other =>
        match other with
        | .suspRec C' nT' sT' mt' x' =>
            match C.beqFast C' with
            | Bool.false => Bool.false
            | Bool.true =>
                match nT.beqFast nT' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match sT.beqFast sT' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        match mt.beqFast mt' with
                        | Bool.false => Bool.false
                        | Bool.true =>
                            x.beqFast x'
        | _ => Bool.false
    | .squash x y r, other =>
        match other with
        | .squash x' y' r' =>
            match Dim.beq r r' with
            | Bool.false => Bool.false
            | Bool.true =>
                match x.beqFast x' with
                | Bool.false => Bool.false
                | Bool.true =>
                    y.beqFast y'
        | _ => Bool.false
    | .truncRec C f sq x, other =>
        match other with
        | .truncRec C' f' sq' x' =>
            match C.beqFast C' with
            | Bool.false => Bool.false
            | Bool.true =>
                match f.beqFast f' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match sq.beqFast sq' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        x.beqFast x'
        | _ => Bool.false
    | .idIn φ p, other =>
        match other with
        | .idIn φ' p' =>
            match φ.beqFast φ' with
            | Bool.false => Bool.false
            | Bool.true =>
                p.beqFast p'
        | _ => Bool.false
    | .idRec A a0 C dT e, other =>
        match other with
        | .idRec A' a0' C' dT' e' =>
            match A.beqFast A' with
            | Bool.false => Bool.false
            | Bool.true =>
                match a0.beqFast a0' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match C.beqFast C' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        match dT.beqFast dT' with
                        | Bool.false => Bool.false
                        | Bool.true =>
                            e.beqFast e'
        | _ => Bool.false
    | .cId a a0 a1, other =>
        match other with
        | .cId a' a0' a1' =>
            match a.beqFast a' with
            | Bool.false => Bool.false
            | Bool.true =>
                match a0.beqFast a0' with
                | Bool.false => Bool.false
                | Bool.true =>
                    a1.beqFast a1'
        | _ => Bool.false
    | .quotTrunc x y p q r s, other =>
        match other with
        | .quotTrunc x' y' p' q' r' s' =>
            match Dim.beq r r' with
            | Bool.false => Bool.false
            | Bool.true =>
                match Dim.beq s s' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match x.beqFast x' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        match y.beqFast y' with
                        | Bool.false => Bool.false
                        | Bool.true =>
                            match p.beqFast p' with
                            | Bool.false => Bool.false
                            | Bool.true =>
                                q.beqFast q'
        | _ => Bool.false
    | .quotRec C f eq tr x, other =>
        match other with
        | .quotRec C' f' eq' tr' x' =>
            match C.beqFast C' with
            | Bool.false => Bool.false
            | Bool.true =>
                match f.beqFast f' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match eq.beqFast eq' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        match tr.beqFast tr' with
                        | Bool.false => Bool.false
                        | Bool.true =>
                            x.beqFast x'
        | _ => Bool.false
    | .cQuot a r, other =>
        match other with
        | .cQuot a' r' =>
            match a.beqFast a' with
            | Bool.false => Bool.false
            | Bool.true =>
                r.beqFast r'
        | _ => Bool.false
    | .pushoutRec M fl fr fg x, other =>
        match other with
        | .pushoutRec M' fl' fr' fg' x' =>
            match M.beqFast M' with
            | Bool.false => Bool.false
            | Bool.true =>
                match fl.beqFast fl' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match fr.beqFast fr' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        match fg.beqFast fg' with
                        | Bool.false => Bool.false
                        | Bool.true =>
                            x.beqFast x'
        | _ => Bool.false
    | .cPushout a b c f g, other =>
        match other with
        | .cPushout a' b' c' f' g' =>
            match a.beqFast a' with
            | Bool.false => Bool.false
            | Bool.true =>
                match b.beqFast b' with
                | Bool.false => Bool.false
                | Bool.true =>
                    match c.beqFast c' with
                    | Bool.false => Bool.false
                    | Bool.true =>
                        match f.beqFast f' with
                        | Bool.false => Bool.false
                        | Bool.true =>
                            g.beqFast g'
        | _ => Bool.false
end


/-! ### `beqFast` is `decide` -/

theorem Lvl.beqFast_eq : (a b : Lvl) → a.beqFast b = decide (a = b)
  | .zero, b => by cases b <;> rfl
  | .succ a, b => by
      cases b <;> simp only [Lvl.beqFast] <;> try rfl
      rename_i b; simp [Lvl.beqFast_eq a b]
  | .lmax a1 a2, b => by
      cases b <;> simp only [Lvl.beqFast] <;> try rfl
      rename_i b1 b2
      rw [Lvl.beqFast_eq a1 b1]
      by_cases h : a1 = b1 <;> simp [h, Lvl.beqFast_eq a2 b2]
  | .lvar i, b => by
      cases b <;> simp only [Lvl.beqFast] <;> try rfl
      rename_i j; by_cases h : i = j <;> simp [h]

theorem Lvl.listBeqFast_eq : (us vs : List Lvl) → Lvl.listBeqFast us vs = decide (us = vs)
  | [], vs => by cases vs <;> rfl
  | l :: us, vs => by
      cases vs <;> simp only [Lvl.listBeqFast] <;> try rfl
      rename_i l' vs
      rw [Lvl.beqFast_eq l l']
      by_cases h : l = l' <;> simp [h, Lvl.listBeqFast_eq us vs]

theorem Cof.beqFast_eq {d : Nat} : (a b : Cof d) → a.beqFast b = decide (a = b)
  | .ceq r s, b => by
      cases b <;> simp only [Cof.beqFast] <;> try rfl
      rename_i r' s'
      rw [Dim.beq_eq_decide, Dim.beq_eq_decide]
      by_cases h : r = r' <;> simp [h]
  | .cor a1 a2, b => by
      cases b <;> simp only [Cof.beqFast] <;> try rfl
      rename_i b1 b2
      rw [Cof.beqFast_eq a1 b1]
      by_cases h : a1 = b1 <;> simp [h, Cof.beqFast_eq a2 b2]
  | .cand a1 a2, b => by
      cases b <;> simp only [Cof.beqFast] <;> try rfl
      rename_i b1 b2
      rw [Cof.beqFast_eq a1 b1]
      by_cases h : a1 = b1 <;> simp [h, Cof.beqFast_eq a2 b2]
  | .call a, b => by
      cases b <;> simp only [Cof.beqFast] <;> try rfl
      rename_i b; simp [Cof.beqFast_eq a b]

theorem TyLeaf.beqFast_eq (a b : TyLeaf) : a.beqFast b = decide (a = b) := by
  cases a <;> cases b <;> simp [TyLeaf.beqFast, Lvl.beqFast_eq]

theorem TmLeaf.beqFast_eq (a b : TmLeaf) : a.beqFast b = decide (a = b) := by
  cases a <;> cases b <;> simp only [TmLeaf.beqFast, Lvl.beqFast_eq] <;> try rfl
  all_goals first
    | (rename_i k k'; by_cases h : k = k' <;> simp [h]; done)
    | (rename_i l j l' j'; by_cases h : l = l' <;> simp [h]; done)
    | simp

/-- One case of `Ty.beqFast_eq`/`Tm.beqFast_eq`: unfold one level, split on the second argument's
    constructor, then follow the comparisons in order. -/
local macro "beq_eq_case" : tactic => `(tactic| (
  first | intro b | rename_i b
  first | unfold Ty.beqFast | unfold Tm.beqFast
  split
  all_goals try simp only [TyLeaf.beqFast_eq, TmLeaf.beqFast_eq, Cof.beqFast_eq,
      Lvl.listBeqFast_eq, Dim.beq_eq_decide, TyUnOp.beq_eq_decide, BinderKind.beq_eq_decide,
      TmUnOp.beq_eq_decide, TmBinOp.beq_eq_decide, TmDim1Op.beq_eq_decide,
      TmTriDim1Op.beq_eq_decide, Fin.val_inj, *]
  all_goals repeat' (split <;> (try simp only [TyLeaf.beqFast_eq, TmLeaf.beqFast_eq,
      Cof.beqFast_eq, Lvl.listBeqFast_eq, Dim.beq_eq_decide, TyUnOp.beq_eq_decide,
      BinderKind.beq_eq_decide, TmUnOp.beq_eq_decide, TmBinOp.beq_eq_decide,
      TmDim1Op.beq_eq_decide, TmTriDim1Op.beq_eq_decide, Fin.val_inj, *] at *))
  all_goals try simp_all
  all_goals (intro h; subst h; rename_i hne; first | (apply hne <;> rfl) | simp at hne)))

theorem Ty.beqFast_eq {d n : Nat} (A B : Ty d n) : A.beqFast B = decide (A = B) := by
  revert B
  induction A using Ty.rec (motive_2 := fun _ _ a => ∀ b, a.beqFast b = decide (a = b))
  all_goals beq_eq_case

theorem Tm.beqFast_eq {d n : Nat} (a b : Tm d n) : a.beqFast b = decide (a = b) := by
  revert b
  induction a using Tm.rec (motive_1 := fun _ _ A => ∀ B, A.beqFast B = decide (A = B))
  all_goals beq_eq_case

end Feijoa.Syntax
