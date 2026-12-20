module

public import Feijoa.Syntax.Term

@[expose] public section

/-!
# Zero-Cast Dual-Scope Substitutions (`Feijoa.Syntax.Subst`)

Dimension substitutions (`dsubst`), term renamings (`tren`), parallel term
substitutions (`tsubst`), single/double substitution helpers, closed weakening,
and context lookup/reindexing for Fragment `F1`.
-/

namespace Feijoa.Syntax

/-! ## Term Renamings (`TRen`) -/

/-- Term variable renaming from scope `n` to scope `m`. -/
abbrev TRen (m n : Nat) := Fin n → Fin m

namespace TRen

def id {n : Nat} : TRen n n := fun x => x

def comp {p m n : Nat} (ρ₂ : TRen p m) (ρ₁ : TRen m n) : TRen p n :=
  fun x => ρ₂ (ρ₁ x)

def shift {n : Nat} : TRen (n + 1) n := Fin.succ

def lift {m n : Nat} (ρ : TRen m n) : TRen (m + 1) (n + 1) :=
  Fin.cases 0 (fun x => (ρ x).succ)

def lift2 {m n : Nat} (ρ : TRen m n) : TRen (m + 2) (n + 2) :=
  lift (lift ρ)

def lift3 {m n : Nat} (ρ : TRen m n) : TRen (m + 3) (n + 3) :=
  lift (lift2 ρ)

/-- Renaming mapping `Γ, x : List A` into `Γ, h : A, t : List A` via `x ↦ t` (`var 0`),
    weakening older variables by 2 (used for the `rec : C[t]` binder of `listRec`). -/
def listMotive {n : Nat} : TRen (n + 2) (n + 1) :=
  Fin.cases 0 (fun x => x.succ.succ)

/-- Shift term variables by 2 or 3 (used in `quotSetTy` path domains). -/
def shift2 {n : Nat} : TRen (n + 2) n := fun x => x.succ.succ
def shift3 {n : Nat} : TRen (n + 3) n := fun x => x.succ.succ.succ

/-- Renamings mapping `Γ, a : A` into `Γ, a0 : A, a1 : A, rel : R` via `a ↦ a0` (`var 2`) or `a ↦ a1` (`var 1`). -/
def quotEqL {n : Nat} : TRen (n + 3) (n + 1) := Fin.cases 2 (fun x => x.succ.succ.succ)
def quotEqR {n : Nat} : TRen (n + 3) (n + 1) := Fin.cases 1 (fun x => x.succ.succ.succ)

/-- Renamings mapping `Γ, z : Quot A R` into `Γ, x, y, p, q` (`z ↦ x = var 3`) and
    `Γ, x, y, p, q, u` (`z ↦ y = var 3`) for `quotSetTy`. -/
def quotSetX {n : Nat} : TRen (n + 4) (n + 1) := Fin.cases 3 (fun x => x.succ.succ.succ.succ)
def quotSetY {n : Nat} : TRen (n + 5) (n + 1) := Fin.cases 3 (fun x => x.succ.succ.succ.succ.succ)

/-- Unique renaming from empty term scope `0` to any scope `n`. -/
def closed {n : Nat} : TRen n 0 := Fin.elim0

end TRen

/-! ## Dimension Substitution (`dsubst`) -/

mutual
  def Ty.dsubst {k d n : Nat} (σ : DSub k d) : Ty d n → Ty k n
    | .leaf a => .leaf a
    | .unOp op A => .unOp op (A.dsubst σ)
    | .sum A B => .sum (A.dsubst σ) (B.dsubst σ)
    | .binder op A B => .binder op (A.dsubst σ) (B.dsubst σ)
    | .pathP A a0 a1 => .pathP (A.dsubst (DSub.lift σ)) (a0.dsubst σ) (a1.dsubst σ)
    | .el a => .el (a.dsubst σ)
    | .glue φ T e B => .glue (φ.dsubst σ) (T.dsubst σ) (e.dsubst σ) (B.dsubst σ)
    | .id A a0 a1 => .id (A.dsubst σ) (a0.dsubst σ) (a1.dsubst σ)
    | .quot A R => .quot (A.dsubst σ) (R.dsubst σ)
    | .pushout A B C f g =>
        .pushout (A.dsubst σ) (B.dsubst σ) (C.dsubst σ) (f.dsubst σ) (g.dsubst σ)

  def Tm.dsubst {k d n : Nat} (σ : DSub k d) : Tm d n → Tm k n
    | .var x => .var x
    | .const c ls => .const c ls
    | .leaf a => .leaf a
    | .unOp op t => .unOp op (t.dsubst σ)
    | .binOp op a b => .binOp op (a.dsubst σ) (b.dsubst σ)
    | .cBinder op a b => .cBinder op (a.dsubst σ) (b.dsubst σ)
    | .dim1 op t r => .dim1 op (t.dsubst σ) (r.subst σ)
    | .triDim1 op a b c r => .triDim1 op (a.dsubst σ) (b.dsubst σ) (c.dsubst σ) (r.subst σ)
    | .coeHit A r r' b => .coeHit (A.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ) (b.dsubst σ)
    | .emptyRec C t => .emptyRec (C.dsubst σ) (t.dsubst σ)
    | .boolRec C t u0 u1 => .boolRec (C.dsubst σ) (t.dsubst σ) (u0.dsubst σ) (u1.dsubst σ)
    | .natRec C z s t => .natRec (C.dsubst σ) (z.dsubst σ) (s.dsubst σ) (t.dsubst σ)
    | .sumRec C u v t => .sumRec (C.dsubst σ) (u.dsubst σ) (v.dsubst σ) (t.dsubst σ)
    | .lam A t => .lam (A.dsubst σ) (t.dsubst σ)
    | .plam t => .plam (t.dsubst (DSub.lift σ))
    | .split φ t ψ u => .split (φ.dsubst σ) (t.dsubst σ) (ψ.dsubst σ) (u.dsubst σ)
    | .com A r r' φ t b =>
        .com (A.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
          (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ)
    | .fhcom A r r' φ t b =>
        .fhcom (A.dsubst σ) (r.subst σ) (r'.subst σ)
          (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ)
    | .ann t A => .ann (t.dsubst σ) (A.dsubst σ)
    | .cPathP a a0 a1 => .cPathP (a.dsubst (DSub.lift σ)) (a0.dsubst σ) (a1.dsubst σ)
    | .cGlue φ t e b => .cGlue (φ.dsubst σ) (t.dsubst σ) (e.dsubst σ) (b.dsubst σ)
    | .glueTm φ T e B t a =>
        .glueTm (φ.dsubst σ) (T.dsubst σ) (e.dsubst σ) (B.dsubst σ) (t.dsubst σ) (a.dsubst σ)
    | .unglue φ e B g => .unglue (φ.dsubst σ) (e.dsubst σ) (B.dsubst σ) (g.dsubst σ)
    | .listRec C z c xs => .listRec (C.dsubst σ) (z.dsubst σ) (c.dsubst σ) (xs.dsubst σ)
    | .loop r => .loop (r.subst σ)
    | .s1Rec C b l x => .s1Rec (C.dsubst σ) (b.dsubst σ) (l.dsubst (DSub.lift σ)) (x.dsubst σ)
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.dsubst σ) (nTerm.dsubst σ) (sTerm.dsubst σ) (m.dsubst (DSub.lift σ)) (x.dsubst σ)
    | .squash x y r => .squash (x.dsubst σ) (y.dsubst σ) (r.subst σ)
    | .truncRec C f sq x => .truncRec (C.dsubst σ) (f.dsubst σ) (sq.dsubst σ) (x.dsubst σ)
    | .idIn φ p => .idIn (φ.dsubst σ) (p.dsubst σ)
    | .idRec A a0 C dTerm e =>
        .idRec (A.dsubst σ) (a0.dsubst σ) (C.dsubst σ) (dTerm.dsubst σ) (e.dsubst σ)
    | .cId a a0 a1 => .cId (a.dsubst σ) (a0.dsubst σ) (a1.dsubst σ)
    | .quotTrunc x y p q r s =>
        .quotTrunc (x.dsubst σ) (y.dsubst σ) (p.dsubst σ) (q.dsubst σ) (r.subst σ) (s.subst σ)
    | .quotRec C f eq tr x =>
        .quotRec (C.dsubst σ) (f.dsubst σ) (eq.dsubst σ) (tr.dsubst σ) (x.dsubst σ)
    | .cQuot a r => .cQuot (a.dsubst σ) (r.dsubst σ)
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (M.dsubst σ) (fl.dsubst σ) (fr.dsubst σ) (fg.dsubst (DSub.lift σ)) (x.dsubst σ)
    | .cPushout a b c f g =>
        .cPushout (a.dsubst σ) (b.dsubst σ) (c.dsubst σ) (f.dsubst σ) (g.dsubst σ)
end

/-! ## Term Variable Renaming (`tren`) -/

mutual
  def Ty.tren {d m n : Nat} (ρ : TRen m n) : Ty d n → Ty d m
    | .leaf a => .leaf a
    | .unOp op A => .unOp op (A.tren ρ)
    | .sum A B => .sum (A.tren ρ) (B.tren ρ)
    | .binder op A B => .binder op (A.tren ρ) (B.tren (TRen.lift ρ))
    | .pathP A a0 a1 => .pathP (A.tren ρ) (a0.tren ρ) (a1.tren ρ)
    | .el a => .el (a.tren ρ)
    | .glue φ T e B => .glue φ (T.tren ρ) (e.tren ρ) (B.tren ρ)
    | .id A a0 a1 => .id (A.tren ρ) (a0.tren ρ) (a1.tren ρ)
    | .quot A R => .quot (A.tren ρ) (R.tren (TRen.lift2 ρ))
    | .pushout A B C f g =>
        .pushout (A.tren ρ) (B.tren ρ) (C.tren ρ) (f.tren ρ) (g.tren ρ)

  def Tm.tren {d m n : Nat} (ρ : TRen m n) : Tm d n → Tm d m
    | .var x => .var (ρ x)
    | .const c ls => .const c ls
    | .leaf a => .leaf a
    | .unOp op t => .unOp op (t.tren ρ)
    | .binOp op a b => .binOp op (a.tren ρ) (b.tren ρ)
    | .cBinder op a b => .cBinder op (a.tren ρ) (b.tren (TRen.lift ρ))
    | .dim1 op t r => .dim1 op (t.tren ρ) r
    | .triDim1 op a b c r => .triDim1 op (a.tren ρ) (b.tren ρ) (c.tren ρ) r
    | .coeHit A r r' b => .coeHit (A.tren ρ) r r' (b.tren ρ)
    | .emptyRec C t => .emptyRec (C.tren (TRen.lift ρ)) (t.tren ρ)
    | .boolRec C t u0 u1 => .boolRec (C.tren (TRen.lift ρ)) (t.tren ρ) (u0.tren ρ) (u1.tren ρ)
    | .natRec C z s t => .natRec (C.tren (TRen.lift ρ)) (z.tren ρ) (s.tren (TRen.lift2 ρ)) (t.tren ρ)
    | .sumRec C u v t =>
        .sumRec (C.tren (TRen.lift ρ)) (u.tren (TRen.lift ρ)) (v.tren (TRen.lift ρ)) (t.tren ρ)
    | .lam A t => .lam (A.tren ρ) (t.tren (TRen.lift ρ))
    | .plam t => .plam (t.tren ρ)
    | .split φ t ψ u => .split φ (t.tren ρ) ψ (u.tren ρ)
    | .com A r r' φ t b => .com (A.tren ρ) r r' φ (t.tren ρ) (b.tren ρ)
    | .fhcom A r r' φ t b => .fhcom (A.tren ρ) r r' φ (t.tren ρ) (b.tren ρ)
    | .ann t A => .ann (t.tren ρ) (A.tren ρ)
    | .cPathP a a0 a1 => .cPathP (a.tren ρ) (a0.tren ρ) (a1.tren ρ)
    | .cGlue φ t e b => .cGlue φ (t.tren ρ) (e.tren ρ) (b.tren ρ)
    | .glueTm φ T e B t a => .glueTm φ (T.tren ρ) (e.tren ρ) (B.tren ρ) (t.tren ρ) (a.tren ρ)
    | .unglue φ e B g => .unglue φ (e.tren ρ) (B.tren ρ) (g.tren ρ)
    | .listRec C z c xs =>
        .listRec (C.tren (TRen.lift ρ)) (z.tren ρ) (c.tren (TRen.lift3 ρ)) (xs.tren ρ)
    | .loop r => .loop r
    | .s1Rec C b l x => .s1Rec (C.tren (TRen.lift ρ)) (b.tren ρ) (l.tren ρ) (x.tren ρ)
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.tren (TRen.lift ρ)) (nTerm.tren ρ) (sTerm.tren ρ) (m.tren (TRen.lift ρ)) (x.tren ρ)
    | .squash x y r => .squash (x.tren ρ) (y.tren ρ) r
    | .truncRec C f sq x =>
        .truncRec (C.tren (TRen.lift ρ)) (f.tren (TRen.lift ρ)) (sq.tren ρ) (x.tren ρ)
    | .idIn φ p => .idIn φ (p.tren ρ)
    | .idRec A a0 C dTerm e =>
        .idRec (A.tren ρ) (a0.tren ρ) (C.tren (TRen.lift2 ρ)) (dTerm.tren ρ) (e.tren ρ)
    | .cId a a0 a1 => .cId (a.tren ρ) (a0.tren ρ) (a1.tren ρ)
    | .quotTrunc x y p q r s => .quotTrunc (x.tren ρ) (y.tren ρ) (p.tren ρ) (q.tren ρ) r s
    | .quotRec C f eq tr x =>
        .quotRec (C.tren (TRen.lift ρ)) (f.tren (TRen.lift ρ)) (eq.tren ρ) (tr.tren ρ) (x.tren ρ)
    | .cQuot a r => .cQuot (a.tren ρ) (r.tren (TRen.lift2 ρ))
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (M.tren (TRen.lift ρ)) (fl.tren (TRen.lift ρ)) (fr.tren (TRen.lift ρ))
          (fg.tren (TRen.lift ρ)) (x.tren ρ)
    | .cPushout a b c f g =>
        .cPushout (a.tren ρ) (b.tren ρ) (c.tren ρ) (f.tren ρ) (g.tren ρ)
end

/-! ## Parallel Term Substitution (`TSub`, `tsubst`) -/

/-- Parallel term substitution mapping `n` term variables to terms in `(d, m)`. -/
abbrev TSub (d m n : Nat) := Fin n → Tm d m

namespace TSub

def id {d n : Nat} : TSub d n n := Tm.var

def ofRen {d m n : Nat} (ρ : TRen m n) : TSub d m n :=
  fun x => .var (ρ x)

def shift {d n : Nat} : TSub d (n + 1) n :=
  ofRen TRen.shift

def lift {d m n : Nat} (γ : TSub d m n) : TSub d (m + 1) (n + 1) :=
  Fin.cases (.var 0) (fun x => (γ x).tren TRen.shift)

def lift2 {d m n : Nat} (γ : TSub d m n) : TSub d (m + 2) (n + 2) :=
  lift (lift γ)

def lift3 {d m n : Nat} (γ : TSub d m n) : TSub d (m + 3) (n + 3) :=
  lift (lift2 γ)

/-- Substitute `u` for the innermost term variable `0`. -/
def single {d n : Nat} (u : Tm d n) : TSub d n (n + 1) :=
  Fin.cases u Tm.var

/-- Replace innermost term variable `0` by `u` in scope `n + 1`, keeping older variables shifted. -/
def replace0 {d n : Nat} (u : Tm d (n + 1)) : TSub d (n + 1) (n + 1) :=
  Fin.cases u (fun x => .var x.succ)

/-- Substitute `u0` for innermost `0` and `u1` for `1` (used in `natRec` β). -/
def pair2 {d n : Nat} (u1 u0 : Tm d n) : TSub d n (n + 2) :=
  Fin.cases u0 (Fin.cases u1 Tm.var)

/-- Substitute `u0` for `0`, `u1` for `1`, and `u2` for `2` (used in `listRec` β). -/
def pair3 {d n : Nat} (u2 u1 u0 : Tm d n) : TSub d n (n + 3) :=
  Fin.cases u0 (Fin.cases u1 (Fin.cases u2 Tm.var))

/-- Apply a dimension substitution pointwise to a term substitution. -/
def dsubst {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) : TSub k m n :=
  fun x => (γ x).dsubst σ

/-- Shift a term substitution under one fresh dimension binder (`γ↑_dim`). -/
def dshift {d m n : Nat} (γ : TSub d m n) : TSub (d + 1) m n :=
  dsubst DSub.shift γ

/-- Unique term substitution from empty term scope `0` to `(d, n)`. -/
def closed {d n : Nat} : TSub d n 0 := Fin.elim0

/-- Substitution `C[succ n / x]` mapping `Γ, x : Nat` into `Γ, n : Nat, r : C`. -/
def natStep {d n : Nat} : TSub d (n + 2) (n + 1) :=
  Fin.cases (.succ (.var 1)) (fun x => .var x.succ.succ)

/-- Substitution `C[cons h t / x]` mapping `Γ, x : List A` into `Γ, h : A, t : List A, r : C[t]`. -/
def listStep {d n : Nat} : TSub d (n + 3) (n + 1) :=
  Fin.cases (.cons (.var 2) (.var 1)) (fun x => .var x.succ.succ.succ)

/-- Substitution `C[inl y / x]` mapping `Γ, x : Sum A B` into `Γ, y : A`. -/
def inlSub {d n : Nat} : TSub d (n + 1) (n + 1) :=
  Fin.cases (.inl (.var 0)) (fun x => .var x.succ)

/-- Substitution `C[inr z / x]` mapping `Γ, x : Sum A B` into `Γ, z : B`. -/
def inrSub {d n : Nat} : TSub d (n + 1) (n + 1) :=
  Fin.cases (.inr (.var 0)) (fun x => .var x.succ)

/-- Substitution `C↑[merid a i / x]` mapping `Γ↑, x : Susp A↑` into `Γ↑, a : A↑` (dim `0` = `i`). -/
def suspMerid {d n : Nat} : TSub (d + 1) (n + 1) (n + 1) :=
  Fin.cases (.merid (.var 0) (.var 0)) (fun x => .var x.succ)

/-- Substitution `C[inTrunc a / x]` mapping `Γ, x : Trunc A` into `Γ, a : A`. -/
def inTruncSub {d n : Nat} : TSub d (n + 1) (n + 1) :=
  Fin.cases (.inTrunc (.var 0)) (fun x => .var x.succ)

/-- Substitution `C↑[squash x y i / z]` mapping `Γ↑, z : Trunc A↑` into `Γ↑, x, y, u, v` (dim `0` = `i`). -/
def truncSquash {d n : Nat} : TSub (d + 1) (n + 4) (n + 1) :=
  Fin.cases (.squash (.var 3) (.var 2) (.var 0)) (fun x => .var x.succ.succ.succ.succ)

/-- Substitution `C[quotIn a / z]` mapping `Γ, z : Quot A R` into `Γ, a : A`. -/
def quotInSub {d n : Nat} : TSub d (n + 1) (n + 1) :=
  Fin.cases (.quotIn (.var 0)) (fun x => .var x.succ)

/-- Substitution `C↑[quotEq a0 a1 rel i / z]` mapping `Γ↑, z : Quot A↑ R↑` into `Γ↑, a0, a1, rel` (dim `0` = `i`). -/
def quotEqSub {d n : Nat} : TSub (d + 1) (n + 3) (n + 1) :=
  Fin.cases (.quotEq (.var 2) (.var 1) (.var 0) (.var 0)) (fun x => .var x.succ.succ.succ)

/-- Substitution `C↑[p @ j / z]` mapping `Γ↑, z : Quot A↑ R↑` into `Γ↑, x, y, p, q, u, v` (dim `0` = `j`, `p = var 3`). -/
def quotSetP {d n : Nat} : TSub (d + 1) (n + 6) (n + 1) :=
  Fin.cases (.papp (.var 3) (.var 0)) (fun x => .var x.succ.succ.succ.succ.succ.succ)

/-- Substitution `C↑[q @ j / z]` mapping `Γ↑, z : Quot A↑ R↑` into `Γ↑, x, y, p, q, u, v, hp` (dim `0` = `j`, `q = var 3`). -/
def quotSetQ {d n : Nat} : TSub (d + 1) (n + 7) (n + 1) :=
  Fin.cases (.papp (.var 3) (.var 0)) (fun x => .var x.succ.succ.succ.succ.succ.succ.succ)

/-- Substitution `C↑↑[quotTrunc x y p q i j / z]` mapping `Γ↑↑, z : Quot A↑↑ R↑↑` into
    `Γ↑↑, x, y, p, q, u, v, hp, hq` (dim `1` = `i`, dim `0` = `j`). -/
def quotTruncSub {d n : Nat} : TSub (d + 2) (n + 8) (n + 1) :=
  Fin.cases (.quotTrunc (.var 7) (.var 6) (.var 5) (.var 4) (.var 1) (.var 0))
    (fun x => .var x.succ.succ.succ.succ.succ.succ.succ.succ)

end TSub

mutual
  def Ty.tsubst {d m n : Nat} (γ : TSub d m n) : Ty d n → Ty d m
    | .leaf a => .leaf a
    | .unOp op A => .unOp op (A.tsubst γ)
    | .sum A B => .sum (A.tsubst γ) (B.tsubst γ)
    | .binder op A B => .binder op (A.tsubst γ) (B.tsubst (TSub.lift γ))
    | .pathP A a0 a1 => .pathP (A.tsubst (TSub.dshift γ)) (a0.tsubst γ) (a1.tsubst γ)
    | .el a => .el (a.tsubst γ)
    | .glue φ T e B => .glue φ (T.tsubst γ) (e.tsubst γ) (B.tsubst γ)
    | .id A a0 a1 => .id (A.tsubst γ) (a0.tsubst γ) (a1.tsubst γ)
    | .quot A R => .quot (A.tsubst γ) (R.tsubst (TSub.lift2 γ))
    | .pushout A B C f g =>
        .pushout (A.tsubst γ) (B.tsubst γ) (C.tsubst γ) (f.tsubst γ) (g.tsubst γ)

  def Tm.tsubst {d m n : Nat} (γ : TSub d m n) : Tm d n → Tm d m
    | .var x => γ x
    | .const c ls => .const c ls
    | .leaf a => .leaf a
    | .unOp op t => .unOp op (t.tsubst γ)
    | .binOp op a b => .binOp op (a.tsubst γ) (b.tsubst γ)
    | .cBinder op a b => .cBinder op (a.tsubst γ) (b.tsubst (TSub.lift γ))
    | .dim1 op t r => .dim1 op (t.tsubst γ) r
    | .triDim1 op a b c r => .triDim1 op (a.tsubst γ) (b.tsubst γ) (c.tsubst γ) r
    | .coeHit A r r' b => .coeHit (A.tsubst (TSub.dshift γ)) r r' (b.tsubst γ)
    | .emptyRec C t => .emptyRec (C.tsubst (TSub.lift γ)) (t.tsubst γ)
    | .boolRec C t u0 u1 => .boolRec (C.tsubst (TSub.lift γ)) (t.tsubst γ) (u0.tsubst γ) (u1.tsubst γ)
    | .natRec C z s t => .natRec (C.tsubst (TSub.lift γ)) (z.tsubst γ) (s.tsubst (TSub.lift2 γ)) (t.tsubst γ)
    | .sumRec C u v t =>
        .sumRec (C.tsubst (TSub.lift γ)) (u.tsubst (TSub.lift γ)) (v.tsubst (TSub.lift γ)) (t.tsubst γ)
    | .lam A t => .lam (A.tsubst γ) (t.tsubst (TSub.lift γ))
    | .plam t => .plam (t.tsubst (TSub.dshift γ))
    | .split φ t ψ u => .split φ (t.tsubst γ) ψ (u.tsubst γ)
    | .com A r r' φ t b =>
        .com (A.tsubst (TSub.dshift γ)) r r' φ (t.tsubst (TSub.dshift γ)) (b.tsubst γ)
    | .fhcom A r r' φ t b =>
        .fhcom (A.tsubst γ) r r' φ (t.tsubst (TSub.dshift γ)) (b.tsubst γ)
    | .ann t A => .ann (t.tsubst γ) (A.tsubst γ)
    | .cPathP a a0 a1 => .cPathP (a.tsubst (TSub.dshift γ)) (a0.tsubst γ) (a1.tsubst γ)
    | .cGlue φ t e b => .cGlue φ (t.tsubst γ) (e.tsubst γ) (b.tsubst γ)
    | .glueTm φ T e B t a =>
        .glueTm φ (T.tsubst γ) (e.tsubst γ) (B.tsubst γ) (t.tsubst γ) (a.tsubst γ)
    | .unglue φ e B g => .unglue φ (e.tsubst γ) (B.tsubst γ) (g.tsubst γ)
    | .listRec C z c xs =>
        .listRec (C.tsubst (TSub.lift γ)) (z.tsubst γ) (c.tsubst (TSub.lift3 γ)) (xs.tsubst γ)
    | .loop r => .loop r
    | .s1Rec C b l x =>
        .s1Rec (C.tsubst (TSub.lift γ)) (b.tsubst γ) (l.tsubst (TSub.dshift γ)) (x.tsubst γ)
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.tsubst (TSub.lift γ)) (nTerm.tsubst γ) (sTerm.tsubst γ)
          (m.tsubst (TSub.lift (TSub.dshift γ))) (x.tsubst γ)
    | .squash x y r => .squash (x.tsubst γ) (y.tsubst γ) r
    | .truncRec C f sq x =>
        .truncRec (C.tsubst (TSub.lift γ)) (f.tsubst (TSub.lift γ)) (sq.tsubst γ) (x.tsubst γ)
    | .idIn φ p => .idIn φ (p.tsubst γ)
    | .idRec A a0 C dTerm e =>
        .idRec (A.tsubst γ) (a0.tsubst γ) (C.tsubst (TSub.lift2 γ)) (dTerm.tsubst γ) (e.tsubst γ)
    | .cId a a0 a1 => .cId (a.tsubst γ) (a0.tsubst γ) (a1.tsubst γ)
    | .quotTrunc x y p q r s => .quotTrunc (x.tsubst γ) (y.tsubst γ) (p.tsubst γ) (q.tsubst γ) r s
    | .quotRec C f eq tr x =>
        .quotRec (C.tsubst (TSub.lift γ)) (f.tsubst (TSub.lift γ))
          (eq.tsubst γ) (tr.tsubst γ) (x.tsubst γ)
    | .cQuot a r => .cQuot (a.tsubst γ) (r.tsubst (TSub.lift2 γ))
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (M.tsubst (TSub.lift γ)) (fl.tsubst (TSub.lift γ)) (fr.tsubst (TSub.lift γ))
          (fg.tsubst (TSub.lift (TSub.dshift γ))) (x.tsubst γ)
    | .cPushout a b c f g =>
        .cPushout (a.tsubst γ) (b.tsubst γ) (c.tsubst γ) (f.tsubst γ) (g.tsubst γ)
end

/-- Composition of parallel term substitutions `(δ ∘ γ)(x) := (γ x).tsubst δ`. -/
def TSub.comp {d p m n : Nat} (δ : TSub d p m) (γ : TSub d m n) : TSub d p n :=
  fun x => (γ x).tsubst δ

/-! ## Single-Variable & Closed-Weakening Abbreviations -/

abbrev Ty.dshift {d n : Nat} (A : Ty d n) : Ty (d + 1) n := A.dsubst DSub.shift
abbrev Tm.dshift {d n : Nat} (t : Tm d n) : Tm (d + 1) n := t.dsubst DSub.shift

abbrev Ty.dsubst1 {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) : Ty d n := A.dsubst (DSub.single r)
abbrev Tm.dsubst1 {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) : Tm d n := t.dsubst (DSub.single r)

abbrev Ty.tshift {d n : Nat} (A : Ty d n) : Ty d (n + 1) := A.tren TRen.shift
abbrev Tm.tshift {d n : Nat} (t : Tm d n) : Tm d (n + 1) := t.tren TRen.shift

abbrev Ty.tsubst1 {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) : Ty d n := A.tsubst (TSub.single u)
abbrev Tm.tsubst1 {d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) : Tm d n := t.tsubst (TSub.single u)

abbrev Ty.tsubst2 {d n : Nat} (A : Ty d (n + 2)) (u1 u0 : Tm d n) : Ty d n := A.tsubst (TSub.pair2 u1 u0)
abbrev Tm.tsubst2 {d n : Nat} (t : Tm d (n + 2)) (u1 u0 : Tm d n) : Tm d n := t.tsubst (TSub.pair2 u1 u0)

abbrev Ty.tsubst3 {d n : Nat} (A : Ty d (n + 3)) (u2 u1 u0 : Tm d n) : Ty d n := A.tsubst (TSub.pair3 u2 u1 u0)
abbrev Tm.tsubst3 {d n : Nat} (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) : Tm d n := t.tsubst (TSub.pair3 u2 u1 u0)

/-- Weaken a closed type `Ty 0 0` into any `(d, n)` scope. -/
abbrev Ty.closedShift {d n : Nat} (A : Ty 0 0) : Ty d n :=
  (A.dsubst DSub.closed).tren TRen.closed

/-- Weaken a closed term `Tm 0 0` into any `(d, n)` scope. -/
abbrev Tm.closedShift {d n : Nat} (t : Tm 0 0) : Tm d n :=
  (t.dsubst DSub.closed).tren TRen.closed

/-! ## Derived Cubical Operations (`coe`, `hcom`) & Kan `com` Reducts -/

/-- Coercion along a line of types (`rule-sheet.md` §2.3): `coe A r r' b := com A r r' ⊥ abort b`. -/
def Tm.coe {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n :=
  .com A r r' .cbot .abort b

/-- Homogeneous Kan composition (`rule-sheet.md` §2.3): `hcom A r r' φ t b := com (_. A) r r' φ t b`. -/
def Tm.hcom {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .com A.dshift r r' φ t b

/-- Angiuli et al. §2.8: `com (i . Π (x : A) B) r r' φ (i . t) b`. -/
def comPiReduct {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let back : Tm (d + 1) (n + 1) :=
    Tm.coe ((A.tshift).dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)
  let backAtR : Tm d (n + 1) :=
    Tm.coe A.tshift r' r (.var 0)
  let B' : Ty (d + 1) (n + 1) := B.tsubst (TSub.replace0 back)
  let tube : Tm (d + 1) (n + 1) := .app t.tshift back
  let cap : Tm d (n + 1) := .app b.tshift backAtR
  .lam (A.dsubst1 r') (.com B' r r' φ tube cap)

/-- Angiuli et al. §2.9: `com (i . Σ (x : A) B) r r' φ (i . t) b`. -/
def comSigmaReduct {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let fstFill : Tm (d + 1) n :=
    .com (A.dsubst DSub.wk1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst b.dshift)
  let p1 : Tm d n := .com A r r' φ (.fst t) (.fst b)
  let p2 : Tm d n := .com (B.tsubst1 fstFill) r r' φ (.snd t) (.snd b)
  .pair p1 p2

/-- Angiuli et al. §2.10: `com (i . PathP (j . A) a0 a1) r r' φ (i . t) b`. -/
def comPathPReduct {d n : Nat} (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let φ_ext : Cof (d + 1) := .cor φ.dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
  let tube : Tm (d + 2) n :=
    .split φ.dshift.dshift (.papp (t.dsubst DSub.wk1) (.var 1))
      (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
      (.split (.ceq (.var 1) .zero) (a0.dsubst DSub.wk1)
              (.ceq (.var 1) .one) (a1.dsubst DSub.wk1))
  let cap : Tm (d + 1) n := .papp b.dshift (.var 0)
  .plam (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube cap)

/-- Filler term `fhcom A r↑ i φ↑ t[wk1] b↑` used by eliminators on `fhcom`. -/
def fhcomFill {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) : Tm (d + 1) n :=
  .fhcom A.dshift r.dshift (.var 0) φ.dshift (t.dsubst DSub.wk1) b.dshift

/-- Sterling & Angiuli (LICS 2021, Fig. 11): `s1Rec C b l (fhcom S1 r r' φ t a)`. -/
def s1RecFhcomReduct {d n : Nat} (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFill .s1 r φ t a
  let C_line : Ty (d + 1) n := C.dshift.tsubst1 fill
  let tube : Tm (d + 1) n := .s1Rec C.dshift b.dshift (l.dsubst DSub.wk1) t
  let cap : Tm d n := .s1Rec C b l a
  .com C_line r r' φ tube cap

/-- Cavallo & Harper (POPL 2019): `suspRec C n s m (fhcom (Susp A) r r' φ t a)`. -/
def suspRecFhcomReduct {d n : Nat} (A : Ty d n) (C : Ty d (n + 1))
    (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFill (.susp A) r φ t a
  let C_line : Ty (d + 1) n := C.dshift.tsubst1 fill
  let tube : Tm (d + 1) n := .suspRec C.dshift nTerm.dshift sTerm.dshift (m.dsubst DSub.wk1) t
  let cap : Tm d n := .suspRec C nTerm sTerm m a
  .com C_line r r' φ tube cap

/-- Unconditional Kan `com` decomposition for `Susp A` (`rule-sheet.md` §5.2):
    `com (i. Susp A) r r' φ (i. u) b ≡ fhcom (Susp A⟨r'⟩) r r' φ (j. coeSusp (A[wk1]) j r'↑ u) (coeSusp A r r' b)`. -/
def comSuspReduct {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.susp (A.dsubst1 r')) r r' φ
    (.coeSusp (A.dsubst DSub.wk1) (.var 0) r'.dshift u)
    (.coeSusp A r r' b)

/-- `coeSusp` push-through on `fhcom` (`rule-sheet.md` §5.2):
    `coeSusp A r r' (fhcom (Susp A⟨r⟩) s s' ψ v c) ≡ fhcom (Susp A⟨r'⟩) s s' ψ (j. coeSusp (A[wk1]) r↑ r'↑ v) (coeSusp A r r' c)`. -/
def coeSuspFhcomReduct {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.susp (A.dsubst1 r')) s s' ψ
    (.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift v)
    (.coeSusp A r r' c)

/-- Derived squash-witness type for `truncRec` (`rule-sheet.md` §5.3, zero `tsubst4`):
    `Π (x : Trunc A) → Π (y : Trunc A) → Π (u : C[x]) → Π (v : C[y]) → PathP (i. C[squash x y i]) u v`. -/
def truncSqTy {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) : Ty d n :=
  .pi (.trunc A)
    (.pi (.trunc A.tshift)
      (.pi C.tshift
        (.pi (C.tren (TRen.lift TRen.shift)).tshift
          (.pathP (C.dshift.tsubst TSub.truncSquash) (.var 1) (.var 0)))))

/-- `truncRec` computation on `squash x y r` (`rule-sheet.md` §5.3):
    `truncRec C f sq (squash x y r) ≡ (sq x y (truncRec C f sq x) (truncRec C f sq y)) @ r`. -/
def truncRecSquashReduct {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1))
    (sq x y : Tm d n) (r : Dim d) : Tm d n :=
  .papp (.app (.app (.app (.app sq x) y) (.truncRec C f sq x)) (.truncRec C f sq y)) r

/-- Cavallo & Harper (POPL 2019): `truncRec C f sq (fhcom (Trunc A) r r' φ t a)`. -/
def truncRecFhcomReduct {d n : Nat} (A : Ty d n) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) (sq : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFill (.trunc A) r φ t a
  let C_line : Ty (d + 1) n := C.dshift.tsubst1 fill
  let tube : Tm (d + 1) n := .truncRec C.dshift f.dshift sq.dshift t
  let cap : Tm d n := .truncRec C f sq a
  .com C_line r r' φ tube cap

/-- Unconditional Kan `com` decomposition for `Trunc A` (`rule-sheet.md` §5.3):
    `com (i. Trunc A) r r' φ (i. u) b ≡ fhcom (Trunc A⟨r'⟩) r r' φ (j. coeTrunc (A[wk1]) j r'↑ u) (coeTrunc A r r' b)`. -/
def comTruncReduct {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.trunc (A.dsubst1 r')) r r' φ
    (.coeTrunc (A.dsubst DSub.wk1) (.var 0) r'.dshift u)
    (.coeTrunc A r r' b)

/-- `coeTrunc` push-through on `fhcom` (`rule-sheet.md` §5.3):
    `coeTrunc A r r' (fhcom (Trunc A⟨r⟩) s s' ψ v c) ≡ fhcom (Trunc A⟨r'⟩) s s' ψ (j. coeTrunc (A[wk1]) r↑ r'↑ v) (coeTrunc A r r' c)`. -/
def coeTruncFhcomReduct {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.trunc (A.dsubst1 r')) s s' ψ
    (.coeTrunc (A.dsubst DSub.wk1) r.dshift r'.dshift v)
    (.coeTrunc A r r' c)

/-- Reflexivity shorthand for Swan's `Id` (`rule-sheet.md` §7.1): `reflId a := idIn ⊤ (<_> a)`. -/
abbrev Tm.reflId {d n : Nat} (a : Tm d n) : Tm d n :=
  .idIn .ctop (.plam a.dshift)

/-- Unconditional Kan `com` decomposition for Swan's `Id` (`rule-sheet.md` §7.2):
    `com (i. Id A a0 a1) r r' φ (i. u) b ≡ fhcom (Id A⟨r'⟩ a0⟨r'⟩ a1⟨r'⟩) r r' φ (j. coeId (A[wk1]) (a0[wk1]) (a1[wk1]) j r'↑ u) (coeId A a0 a1 r r' b)`. -/
def comIdReduct {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) r r' φ
    (.coeId (A.dsubst DSub.wk1) (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) (.var 0) r'.dshift u)
    (.coeId A a0 a1 r r' b)

/-- `coeId` computation on `idIn φ p` (`rule-sheet.md` §7.2):
    `coeId A a0 a1 r r' (idIn φ p) ≡ idIn ((r = r') ∧ φ) (<j> com A r r' [j = 0 -> a0 | j = 1 -> a1] (p @ j))`. -/
def coeIdIdInReduct {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (p : Tm d n) : Tm d n :=
  .idIn (.cand (.ceq r r') φ)
    (.plam (.com (A.dsubst DSub.wk1) r.dshift r'.dshift
      (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
      (.split (.ceq (.var 1) .zero) (a0.dsubst DSub.wk1) (.ceq (.var 1) .one) (a1.dsubst DSub.wk1))
      (.papp p.dshift (.var 0))))

/-- `coeId` push-through on `fhcom` (`rule-sheet.md` §7.2). -/
def coeIdFhcomReduct {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) s s' ψ
    (.coeId (A.dsubst DSub.wk1) (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) r.dshift r'.dshift v)
    (.coeId A a0 a1 r r' c)

/-- Swan's `idRec` (`J`) computation on `idIn φ p` (`rule-sheet.md` §7.2):
    connection-free `hcom` filler yielding strict judgmental `J` on `reflId` (`φ = ⊤`) for every motive `C`. -/
def idRecIdInReduct {d n : Nat} (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) : Tm d n :=
  let φ_i : Cof (d + 1) := .cor φ.dshift (.ceq (.var 0) .zero)
  let φ_ij_l : Cof (d + 2) := φ_i.dshift
  let φ_ij_r : Cof (d + 2) := .ceq (.var 1) .one
  let h : Tm (d + 2) n :=
    .com A.dshift.dshift.dshift .zero (.var 0) (.cor φ_ij_l φ_ij_r)
      (.split φ_ij_l.dshift a0.dshift.dshift.dshift φ_ij_r.dshift
        (.papp p.dshift.dshift.dshift (.var 0)))
      a0.dshift.dshift
  let y : Tm (d + 1) n := h.dsubst1 .one
  let q : Tm (d + 1) n := .idIn φ_i (.plam h)
  .com (C.dshift.tsubst2 y q) .zero .one φ dTerm.dshift dTerm

/-- `idRec` (`J`) computation on `fhcom (Id A a0 a1) r r' φ t a` (`rule-sheet.md` §7.2). -/
def idRecFhcomReduct {d n : Nat} (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFill (.id A a0 a1) r φ t a
  let C_line : Ty (d + 1) n := C.dshift.tsubst2 a1.dshift fill
  let tube : Tm (d + 1) n := .idRec A.dshift a0.dshift C.dshift dTerm.dshift t
  let cap : Tm d n := .idRec A a0 C dTerm a
  .com C_line r r' φ tube cap

/-! ## Fragment `F3` Equivalences & Angiuli et al. §§2.11–2.12 `com` Reducts (`Glue`, `U l`) -/

/-- Homotopy fiber `hfiber A B fn b := Σ (x : A). PathP (_. B) (fn x) b`. -/
def hfiber {d n : Nat} (A B : Ty d n) (fn b : Tm d n) : Ty d n :=
  .sigma A (.pathP B.dshift.tshift (.app fn.tshift (.var 0)) b.tshift)

/-- Contractibility `isContr C := Σ (c : C). Π (x : C). PathP (_. C) c x`. -/
def isContr {d n : Nat} (C : Ty d n) : Ty d n :=
  .sigma C (.pi C.tshift (.pathP C.dshift.tshift.tshift (.var 1) (.var 0)))

/-- Equivalence witness type `isEquivTy A B fn := Π (b : B). isContr (hfiber A B fn b)`. -/
def isEquivTy {d n : Nat} (A B : Ty d n) (fn : Tm d n) : Ty d n :=
  .pi B (isContr (hfiber A.tshift B.tshift fn.tshift (.var 0)))

/-- Contractible-fiber equivalence `equivTy A B := Σ (f : A → B). isEquivTy A B f`. -/
def equivTy {d n : Nat} (A B : Ty d n) : Ty d n :=
  .sigma (.pi A B.tshift) (isEquivTy A.tshift B.tshift (.var 0))

/-- Identity equivalence `idEquiv A : equivTy A A`, using a single Cartesian `hcom`
    to contract `hfiber A A (λ x. x) y` toward `(y, <_> y)` with exact endpoints. -/
def idEquiv {d n : Nat} (A : Ty d n) : Tm d n :=
  let idFn : Tm d n := .lam A (.var 0)
  let fib : Ty d (n + 1) := hfiber A.tshift A.tshift idFn.tshift (.var 0)
  let A2 : Ty d (n + 2) := A.tshift.tshift
  let φi : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tubeX : Tm (d + 2) (n + 2) :=
    .split (.ceq (.var 1) .zero) (Tm.var 1).dshift.dshift
           (.ceq (.var 1) .one) (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0))
  let xLine : Tm (d + 1) (n + 2) :=
    Tm.hcom A2.dshift .one .zero φi tubeX (Tm.var 1).dshift
  let tubeQ : Tm (d + 3) (n + 2) :=
    .split (.ceq (.var 2) .zero) (Tm.var 1).dshift.dshift.dshift
           (.ceq (.var 2) .one) (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0))
  let qSq : Tm (d + 2) (n + 2) :=
    Tm.hcom A2.dshift.dshift .one (.var 0) φi.dshift tubeQ (Tm.var 1).dshift.dshift
  .pair idFn
    (.lam A
      (.pair (.pair (.var 0) (.plam (Tm.var 0).dshift))
        (.lam fib (.plam (.pair xLine (.plam qSq))))))

/-- Angiuli et al. §2.11 (`ComGlue`): lift a glued element to a fiber point of `f.1`. -/
def glueToFiber {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) : Tm d n :=
  .pair g (.plam (Tm.unglue α f B g).dshift)

/-- Angiuli et al. §2.11 (`ComGlue`): extend a partial element `x` under `β` in contractible `A`. -/
def contrExtend {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) : Tm d n :=
  .com A.dshift .zero .one β (.papp (.app (Tm.snd contr).dshift x.dshift) (.var 0)) (.fst contr)

/-- Angiuli et al. §2.11 (`ComGlue`): adjust the base of a glued element so `α` and `β` match. -/
def wglue {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) : Tm d n :=
  .glueTm α T f B (.fst h)
    (.com B.dshift .one .zero (.cor α β)
      (.split α.dshift (.papp (Tm.snd h).dshift (.var 0)) β.dshift (Tm.unglue α f B g).dshift)
      b)

/-- Angiuli et al. §2.11 (`ComGlue`): intermediate composition helper assuming `∀ i. α` is in `c`. -/
def icomGlue {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let α' := α.dsubst1 r'
  let T' := T.dsubst1 r'
  let f' := f.dsubst1 r'
  let B' := B.dsubst1 r'
  let b' := .com B r r' c (.unglue α f B t) (.unglue (α.dsubst1 r) (f.dsubst1 r) (B.dsubst1 r) b)
  let δ := .cor c (.ceq r r')
  let g := .split c (t.dsubst1 r') (.ceq r r') b
  let Afib := hfiber T' B' (.fst f') b'
  wglue α' T' f' B' (contrExtend Afib (.app (.snd f') b') δ (glueToFiber α' f' B' g)) b' δ g

/-- Angiuli et al. §2.11: `com (i . Glue α T f B) r r' c (i . t) b`. -/
def comGlueReduct {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let fillT := .com (T.dsubst DSub.wk1) r.dshift (.var 0) c.dshift (t.dsubst DSub.wk1) b.dshift
  icomGlue α T f B r r' (.cor c (.call α)) (.split c.dshift t (Cof.call α).dshift fillT) b

/-- Angiuli et al. §2.12: `com (_. U l) r r' α (i . t) b` reduces to `cGlue (α ∨ r = r')`,
    transporting `snd (idEquiv (El (t⟨r'/i⟩)))` along `j : r' → r` so the overlap `α ∧ r = r'`
    holds judgmentally by `com_refl`. -/
def comUReduct {d n : Nat} (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let A_line : Ty (d + 1) n := .el t
  let A_r' : Ty d n := .el (t.dsubst1 r')
  let f_j : Tm (d + 1) n :=
    .lam A_r'.dshift (Tm.coe (A_line.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))
  let f_r : Tm d n :=
    .lam A_r' (Tm.coe A_line.tshift r' r (.var 0))
  let E_line : Ty (d + 1) n := isEquivTy A_r'.dshift A_line f_j
  let e_α : Tm d n := .pair f_r (Tm.coe E_line r' r (.snd (idEquiv A_r')))
  .cGlue (.cor α (.ceq r r'))
    (.split α (t.dsubst1 r') (.ceq r r') b)
    (.split α e_α (.ceq r r') (idEquiv (.el b)))
    b

/-! ## Fragment `F6a`: Set Quotient (`Quot A R`) Eliminator Types & Kan/Coercion Reducts -/

/-- Path-equality premise type for `quotRec` (`rule-sheet.md` §8.1):
    `Π (a0 : A) (a1 : A) (rel : R[a0, a1]) -> PathP (i. C[quotEq a0 a1 rel i]) (f[a0]) (f[a1])`. -/
def quotEqTy {d n : Nat} (A : Ty d n) (R : Ty d (n + 2))
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) : Ty d n :=
  .pi A (.pi A.tshift (.pi R
    (.pathP (C.dshift.tsubst TSub.quotEqSub) (f.tren TRen.quotEqL) (f.tren TRen.quotEqR))))

/-- Dependent h-set premise type for `quotRec` (`rule-sheet.md` §8.1):
    `Π (x y : Quot A R) (p q : PathP (_. Quot A R) x y) (u : C[x]) (v : C[y])
       (hp : PathP (j. C[p @ j]) u v) (hq : PathP (j. C[q @ j]) u v) ->
       PathP (i. PathP (j. C[quotTrunc x y p q i j]) u v) hp hq`. -/
def quotSetTy {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) : Ty d n :=
  let Q : Ty d n := .quot A R
  .pi Q
    (.pi Q.tshift
      (.pi (.pathP (Q.dshift.tren TRen.shift2) (.var 1) (.var 0))
        (.pi (.pathP (Q.dshift.tren TRen.shift3) (.var 2) (.var 1))
          (.pi (C.tren TRen.quotSetX)
            (.pi (C.tren TRen.quotSetY)
              (.pi (.pathP (C.dshift.tsubst TSub.quotSetP) (.var 1) (.var 0))
                (.pi (.pathP (C.dshift.tsubst TSub.quotSetQ) (.var 2) (.var 1))
                  (.pathP
                    (.pathP (C.dshift.dshift.tsubst TSub.quotTruncSub) (.var 3) (.var 2))
                    (.var 1) (.var 0)))))))))

/-- `quotRec` computation on `quotEq a0 a1 rel r`:
    `quotRec C f eq tr (quotEq a0 a1 rel r) ≡ (eq a0 a1 rel) @ r`. -/
def quotRecEqReduct {d n : Nat} (eq a0 a1 rel : Tm d n) (r : Dim d) : Tm d n :=
  .papp (.app (.app (.app eq a0) a1) rel) r

/-- `quotRec` computation on `quotTrunc x y p q r s`:
    `quotRec C f eq tr (quotTrunc x y p q r s) ≡ (tr x y p q (rec x) (rec y) (<j> rec (p @ j)) (<j> rec (q @ j))) @ r @ s`. -/
def quotRecTruncReduct {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1))
    (eq tr x y p q : Tm d n) (r s : Dim d) : Tm d n :=
  let rx := Tm.quotRec C f eq tr x
  let ry := Tm.quotRec C f eq tr y
  let rp := Tm.plam (.quotRec C.dshift f.dshift eq.dshift tr.dshift (.papp p.dshift (.var 0)))
  let rq := Tm.plam (.quotRec C.dshift f.dshift eq.dshift tr.dshift (.papp q.dshift (.var 0)))
  .papp (.papp (.app (.app (.app (.app (.app (.app (.app (.app tr x) y) p) q) rx) ry) rp) rq) r) s

/-- Cavallo & Harper (POPL 2019): `quotRec C f eq tr (fhcom (Quot A R) r r' φ t a)`. -/
def quotRecFhcomReduct {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) (eq tr : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFill (.quot A R) r φ t a
  let C_line : Ty (d + 1) n := C.dshift.tsubst1 fill
  let tube : Tm (d + 1) n := .quotRec C.dshift f.dshift eq.dshift tr.dshift t
  let cap : Tm d n := .quotRec C f eq tr a
  .com C_line r r' φ tube cap

/-- Relation line `R[j, coe A r j a0, coe A r j a1]` along `j` used by `coeQuot` on `quotEq`. -/
def coeQuotEqRLine {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r : Dim d) (a0 a1 : Tm d n) : Ty (d + 1) n :=
  let a0Line := Tm.coe (A.dsubst DSub.wk1) r.dshift (.var 0) a0.dshift
  let a1Line := Tm.coe (A.dsubst DSub.wk1) r.dshift (.var 0) a1.dshift
  R.tsubst2 a0Line a1Line

/-- `coeQuot` computation on `quotEq a0 a1 rel s` (`rule-sheet.md` §8.1). -/
def coeQuotEqReduct {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) : Tm d n :=
  .quotEq (Tm.coe A r r' a0) (Tm.coe A r r' a1) (Tm.coe (coeQuotEqRLine A R r a0 a1) r r' rel) s

/-- `coeQuot` computation on `quotTrunc x y p q r s` (`rule-sheet.md` §8.1). -/
def coeQuotTruncReduct {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) : Tm d n :=
  let x' := Tm.coeQuot A R t0 t1 x
  let y' := Tm.coeQuot A R t0 t1 y
  let p' := Tm.plam (.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift (.papp p.dshift (.var 0)))
  let q' := Tm.plam (.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift (.papp q.dshift (.var 0)))
  .quotTrunc x' y' p' q' r s

/-- Unconditional Kan `com` decomposition for `Quot A R` (`rule-sheet.md` §8.1):
    `com (i. Quot A R) r r' φ (i. u) b ≡ fhcom (Quot A⟨r'⟩ R⟨r'⟩) r r' φ (j. coeQuot A[wk1] R[wk1] j r'↑ u) (coeQuot A R r r' b)`. -/
def comQuotReduct {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.quot (A.dsubst1 r') (R.dsubst1 r')) r r' φ
    (.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) (.var 0) r'.dshift u)
    (.coeQuot A R r r' b)

/-- `coeQuot` push-through on `fhcom` (`rule-sheet.md` §8.1). -/
def coeQuotFhcomReduct {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.quot (A.dsubst1 r') (R.dsubst1 r')) s s' ψ
    (.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift v)
    (.coeQuot A R r r' c)

/-! ### `F6b` Homotopy Pushout (`Pushout A B C f g`) Substitutions & Reducts -/

/-- Substitution `M[inlP a / z]` mapping `Γ, z : Pushout A B C f g` into `Γ, a : A`. -/
def TSub.inlPSub {d n : Nat} : TSub d (n + 1) (n + 1) :=
  Fin.cases (.inlP (.var 0)) (fun x => .var x.succ)

/-- Substitution `M[inrP b / z]` mapping `Γ, z : Pushout A B C f g` into `Γ, b : B`. -/
def TSub.inrPSub {d n : Nat} : TSub d (n + 1) (n + 1) :=
  Fin.cases (.inrP (.var 0)) (fun x => .var x.succ)

/-- Substitution `t[app f c / a]` mapping `Γ, a : A` into `Γ, c : C`. -/
def TSub.appVarSub {d n : Nat} (f : Tm d n) : TSub d (n + 1) (n + 1) :=
  Fin.cases (.app f.tshift (.var 0)) (fun x => .var x.succ)

/-- Substitution `M↑[glueP f↑ g↑ c i / z]` mapping `Γ↑, z : Pushout A↑ B↑ C↑ f↑ g↑`
    into `Γ↑, c : C↑` (dim `0` = `i`). -/
def TSub.gluePSub {d n : Nat} (f g : Tm d n) : TSub (d + 1) (n + 1) (n + 1) :=
  Fin.cases (.glueP f.dshift.tshift g.dshift.tshift (.var 0) (.var 0)) (fun x => .var x.succ)

/-- Cavallo & Harper (POPL 2019): `pushoutRec M fl fr fg (fhcom (Pushout A B C f g) r r' φ t a)`. -/
def pushoutRecFhcomReduct {d n : Nat} (A B C : Ty d n) (f g : Tm d n)
    (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFill (.pushout A B C f g) r φ t a
  let M_line : Ty (d + 1) n := M.dshift.tsubst1 fill
  let tube : Tm (d + 1) n := .pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t
  let cap : Tm d n := .pushoutRec M fl fr fg a
  .com M_line r r' φ tube cap

/-- Cavallo & Harper (POPL 2019 §4.1) 1-`fhcom` coercion across varying span maps:
    `coePushout A B C f g r r' (glueP _ _ c s)`. -/
def coePushoutGlueReduct {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (c : Tm d n) (s : Dim d) : Tm d n :=
  let P' : Ty d n :=
    .pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')
  let cFill : Tm (d + 1) n := Tm.coe (C.dsubst DSub.wk1) r.dshift (.var 0) c.dshift
  let lBranch : Tm (d + 1) n :=
    .inlP (Tm.coe (A.dsubst DSub.wk1) (.var 0) r'.dshift (.app f cFill))
  let rBranch : Tm (d + 1) n :=
    .inrP (Tm.coe (B.dsubst DSub.wk1) (.var 0) r'.dshift (.app g cFill))
  let tube : Tm (d + 1) n :=
    .split (.ceq s.dshift .zero) lBranch (.ceq s.dshift .one) rBranch
  let cap : Tm d n := .glueP (f.dsubst1 r') (g.dsubst1 r') (Tm.coe C r r' c) s
  .fhcom P' r' r (.cor (.ceq s .zero) (.ceq s .one)) tube cap

/-- Unconditional Kan `com` decomposition for `Pushout A B C f g` (`rule-sheet.md` §8.2). -/
def comPushoutReduct {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) r r' φ
    (.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
      (f.dsubst DSub.wk1) (g.dsubst DSub.wk1) (.var 0) r'.dshift u)
    (.coePushout A B C f g r r' b)

/-- `coePushout` push-through on `fhcom` (`rule-sheet.md` §8.2). -/
def coePushoutFhcomReduct {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) s s' ψ
    (.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
      (f.dsubst DSub.wk1) (g.dsubst DSub.wk1) r.dshift r'.dshift v)
    (.coePushout A B C f g r r' c)

/-! ## Context Lookup and Dimension Reindexing -/

namespace Ctx

/-- Look up variable `x : Fin n` in `Γ : Ctx d n`, weakened to full scope `n`. -/
def lookup {d : Nat} : ∀ {n : Nat}, Ctx d n → Fin n → Ty d n
  | _ + 1, .snoc _ A, ⟨0, _⟩ => A.tshift
  | _ + 1, .snoc Γ _, ⟨k + 1, hk⟩ => (Γ.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩).tshift

@[simp] theorem lookup_zero {d n : Nat} (Γ : Ctx d n) (A : Ty d n) :
    (Ctx.snoc Γ A).lookup 0 = A.tshift := rfl

@[simp] theorem lookup_succ {d n : Nat} (Γ : Ctx d n) (A : Ty d n) (x : Fin n) :
    (Ctx.snoc Γ A).lookup x.succ = (Γ.lookup x).tshift := rfl

/-- Apply a dimension substitution to every type in a local context `Γ`. -/
def dsubst {k d : Nat} (σ : DSub k d) : ∀ {n : Nat}, Ctx d n → Ctx k n
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => .snoc (Γ.dsubst σ) (A.dsubst σ)

/-- Shift every type in `Γ` under one fresh dimension binder (`Γ↑_dim`). -/
abbrev dshift {d n : Nat} (Γ : Ctx d n) : Ctx (d + 1) n :=
  Γ.dsubst DSub.shift

end Ctx

end Feijoa.Syntax
